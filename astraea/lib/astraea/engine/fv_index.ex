defmodule Astraea.Engine.FVIndex do
  @moduledoc """
  Incremental feature-vector index (Leo-III `FVIndex`, Schulz 2013) over clause ids,
  answering the prefilter queries of forward/backward subsumption and backward
  demodulation: which stored vectors are `<=` (resp. `>=`) a query in all 16 lanes.

  The layout is log-structured. New entries go to a short `tail` that is scanned in
  plain Elixir; every `@seal` entries the tail is sealed into a Structure-of-Arrays
  segment (`{16, cap}` `:u16`, `cap` a power of two), and segments of similar size
  are merged, so there are O(log n) segments and each entry is copied O(log n)
  times. Removals only drop the id from `members` (query results are filtered by it, ids are
  never reinserted); dead rows disappear when their segment is next copied.

  Segments are scanned with the native Rustler SIMD table (`backend: :native`,
  a copy-on-branch functionally immutable `ResourceArc` storing contiguous
  `[u16; 16]` rows), the `Astraea.Engine.Kernels` `defn` kernels compiled by
  NxSimd (`backend: :nx_simd`), or the plain-Elixir reference scan
  (`backend: :elixir`).
  """

  alias Astraea.Engine.Kernels
  alias Astraea.Native
  alias Astraea.NxKernel

  @lanes 16
  @max_lane 0xFFFF
  @seal 1024
  @batch_sizes [8, 32, 128]
  @native_compact_min 256

  @type fv :: tuple()
  @type backend :: :native | :nx_simd | :elixir
  @type t :: %__MODULE__{
          backend: backend(),
          tail: [{non_neg_integer(), fv()}],
          tail_size: non_neg_integer(),
          segments: [map()],
          members: MapSet.t(),
          native_ref: reference() | nil,
          native_len: non_neg_integer()
        }

  defstruct backend: :elixir,
            tail: [],
            tail_size: 0,
            segments: [],
            members: MapSet.new(),
            native_ref: nil,
            native_len: 0

  @doc """
  An empty index. `:backend` is `:auto` (native Rustler SIMD when loaded, else
  NxSimd when available, else Elixir), `:native`, `:nx_simd` or `:elixir`.
  """
  @spec new(keyword()) :: t()
  def new(opts \\ []) do
    backend =
      case Keyword.get(opts, :backend, :auto) do
        :auto ->
          cond do
            native_available?() -> :native
            NxKernel.available?() -> :nx_simd
            true -> :elixir
          end

        :native ->
          cond do
            native_available?() -> :native
            NxKernel.available?() -> :nx_simd
            true -> :elixir
          end

        :nx_simd ->
          if NxKernel.available?(), do: :nx_simd, else: :elixir

        :elixir ->
          :elixir
      end

    case backend do
      :native ->
        %__MODULE__{
          backend: :native,
          native_ref: Native.nif_fv_table_new(),
          native_len: 0
        }

      other ->
        %__MODULE__{backend: other}
    end
  end

  @doc "Clamps a list or tuple of 16 lane counts into a `:u16` feature vector."
  @spec fv(Enumerable.t()) :: fv()
  def fv([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]) do
    {
      min(v0, @max_lane),
      min(v1, @max_lane),
      min(v2, @max_lane),
      min(v3, @max_lane),
      min(v4, @max_lane),
      min(v5, @max_lane),
      min(v6, @max_lane),
      min(v7, @max_lane),
      min(v8, @max_lane),
      min(v9, @max_lane),
      min(v10, @max_lane),
      min(v11, @max_lane),
      min(v12, @max_lane),
      min(v13, @max_lane),
      min(v14, @max_lane),
      min(v15, @max_lane)
    }
  end

  def fv(lanes), do: lanes |> Enum.map(&min(&1, @max_lane)) |> List.to_tuple()

  @spec size(t()) :: non_neg_integer()
  def size(%__MODULE__{} = index), do: MapSet.size(index.members)

  @spec member?(t(), non_neg_integer()) :: boolean()
  def member?(%__MODULE__{members: members}, id), do: MapSet.member?(members, id)

  @spec insert(t(), non_neg_integer(), fv()) :: t()
  def insert(%__MODULE__{backend: :native} = index, id, fv) when tuple_size(fv) == @lanes do
    {ref, new_len} =
      Native.nif_fv_table_push(index.native_ref, index.native_len, id, pack_fv(fv))

    %{
      index
      | native_ref: ref,
        native_len: new_len,
        members: MapSet.put(index.members, id)
    }
  end

  def insert(%__MODULE__{} = index, id, fv) when tuple_size(fv) == @lanes do
    index = %{
      index
      | tail: [{id, fv} | index.tail],
        tail_size: index.tail_size + 1,
        members: MapSet.put(index.members, id)
    }

    if index.tail_size >= @seal, do: seal(index), else: index
  end

  @spec delete(t(), Enumerable.t()) :: t()
  def delete(%__MODULE__{backend: :native, members: old_members} = index, ids) do
    members = Enum.reduce(ids, old_members, &MapSet.delete(&2, &1))

    if MapSet.size(members) == MapSet.size(old_members) do
      index
    else
      maybe_compact_native(%{index | members: members})
    end
  end

  def delete(%__MODULE__{} = index, ids) do
    Enum.reduce(ids, index, fn id, acc ->
      %{acc | members: MapSet.delete(acc.members, id)}
    end)
  end

  @doc "Ids whose vector is `<= fv` in every lane (candidate forward subsumers)."
  @spec subsumers(t(), fv()) :: [non_neg_integer()]
  def subsumers(%__MODULE__{backend: :native, native_len: 0}, fv) when tuple_size(fv) == @lanes,
    do: []

  def subsumers(%__MODULE__{backend: :native} = index, fv) when tuple_size(fv) == @lanes do
    index.native_ref
    |> Native.nif_fv_table_query_one(index.native_len, :subsumers, pack_fv(fv))
    |> filter_live(index)
  end

  def subsumers(%__MODULE__{} = index, fv), do: hd(query(index, :subsumers, [fv]))

  @doc "Ids whose vector is `>= fv` in every lane (candidates for backward subsumption)."
  @spec subsumed(t(), fv()) :: [non_neg_integer()]
  def subsumed(%__MODULE__{backend: :native, native_len: 0}, fv) when tuple_size(fv) == @lanes,
    do: []

  def subsumed(%__MODULE__{backend: :native} = index, fv) when tuple_size(fv) == @lanes do
    index.native_ref
    |> Native.nif_fv_table_query_one(index.native_len, :subsumed, pack_fv(fv))
    |> filter_live(index)
  end

  def subsumed(%__MODULE__{} = index, fv), do: hd(query(index, :subsumed, [fv]))

  @doc "`subsumers/2` for many query vectors at once (one kernel call per segment)."
  @spec subsumers_batch(t(), [fv()]) :: [[non_neg_integer()]]
  def subsumers_batch(%__MODULE__{} = index, fvs), do: query(index, :subsumers, fvs)

  @doc "`subsumed/2` for many query vectors at once."
  @spec subsumed_batch(t(), [fv()]) :: [[non_neg_integer()]]
  def subsumed_batch(%__MODULE__{} = index, fvs), do: query(index, :subsumed, fvs)

  @doc "Reference lane test: `a <= b` in every lane."
  @spec le?(fv(), fv()) :: boolean()
  def le?(a, b) do
    elem(a, 0) <= elem(b, 0) and elem(a, 1) <= elem(b, 1) and
      elem(a, 2) <= elem(b, 2) and elem(a, 3) <= elem(b, 3) and
      elem(a, 4) <= elem(b, 4) and elem(a, 5) <= elem(b, 5) and
      elem(a, 6) <= elem(b, 6) and elem(a, 7) <= elem(b, 7) and
      elem(a, 8) <= elem(b, 8) and elem(a, 9) <= elem(b, 9) and
      elem(a, 10) <= elem(b, 10) and elem(a, 11) <= elem(b, 11) and
      elem(a, 12) <= elem(b, 12) and elem(a, 13) <= elem(b, 13) and
      elem(a, 14) <= elem(b, 14) and elem(a, 15) <= elem(b, 15)
  end

  # ---------------------------------------------------------------------------
  # Queries
  # ---------------------------------------------------------------------------

  defp query(_index, _dir, []), do: []

  defp query(%__MODULE__{backend: :native, native_len: 0}, _dir, fvs) do
    Enum.map(fvs, fn _ -> [] end)
  end

  defp query(%__MODULE__{backend: :native} = index, dir, [fv]) do
    raw = Native.nif_fv_table_query_one(index.native_ref, index.native_len, dir, pack_fv(fv))
    [filter_live(raw, index)]
  end

  defp query(%__MODULE__{backend: :native} = index, dir, fvs) do
    raw_lists =
      Native.nif_fv_table_query(index.native_ref, index.native_len, dir, pack_fvs(fvs))

    if MapSet.size(index.members) == index.native_len do
      raw_lists
    else
      members = index.members
      Enum.map(raw_lists, fn ids -> Enum.filter(ids, &MapSet.member?(members, &1)) end)
    end
  end

  defp query(%__MODULE__{} = index, dir, fvs) do
    from_segments =
      Enum.reduce(index.segments, Enum.map(fvs, fn _ -> [] end), fn seg, acc ->
        Enum.zip_with(scan_segment(index.backend, seg, dir, fvs), acc, &++/2)
      end)

    Enum.zip_with(fvs, from_segments, fn fv, found ->
      tail = for {id, row} <- index.tail, hit?(dir, row, fv), do: id
      Enum.filter(tail ++ found, &MapSet.member?(index.members, &1))
    end)
  end

  defp filter_live(ids, %__MODULE__{native_len: len, members: members}) do
    if MapSet.size(members) == len do
      ids
    else
      Enum.filter(ids, &MapSet.member?(members, &1))
    end
  end

  defp maybe_compact_native(%__MODULE__{native_len: len, members: members} = index) do
    live = MapSet.size(members)
    dead = len - live

    cond do
      live == 0 and len > 0 ->
        %{index | native_ref: Native.nif_fv_table_new(), native_len: 0}

      dead >= max(@native_compact_min, div(len, 2)) ->
        {new_ref, new_len} =
          Native.nif_fv_table_compact(index.native_ref, len, MapSet.to_list(members))

        %{index | native_ref: new_ref, native_len: new_len}

      true ->
        index
    end
  end

  defp native_available? do
    case :persistent_term.get({__MODULE__, :native_available}, :unknown) do
      val when is_boolean(val) ->
        val

      :unknown ->
        available = probe_native()
        :persistent_term.put({__MODULE__, :native_available}, available)
        available
    end
  end

  defp probe_native do
    if Code.ensure_loaded?(Native) and function_exported?(Native, :nif_fv_table_new, 0) do
      try do
        _ref = Native.nif_fv_table_new()
        true
      rescue
        ErlangError -> false
      end
    else
      false
    end
  end

  defp hit?(:subsumers, row, fv), do: le?(row, fv)
  defp hit?(:subsumed, row, fv), do: le?(fv, row)

  defp scan_segment(:nx_simd, seg, dir, fvs) do
    case simd_scan(seg, dir, fvs) do
      nil -> elixir_scan(seg, dir, fvs)
      found -> found
    end
  end

  defp scan_segment(:elixir, seg, dir, fvs), do: elixir_scan(seg, dir, fvs)

  defp elixir_scan(seg, dir, fvs) do
    Enum.map(fvs, fn fv -> for {id, row} <- seg.rows, hit?(dir, row, fv), do: id end)
  end

  # One query: the single-vector kernel. Several: the batch kernel, padded to the
  # next batch size, in chunks of the largest one.
  defp simd_scan(seg, dir, [fv]) do
    with runner when runner != nil <- Kernels.runner(dir, [{@lanes}, {@lanes, seg.cap}]) do
      mask = runner.(Nx.from_binary(pack_fv(fv), :u16), seg.tensor) |> Nx.to_binary()
      [mask_ids(mask, 0, seg)]
    end
  end

  defp simd_scan(seg, dir, fvs) do
    fvs
    |> Enum.chunk_every(List.last(@batch_sizes))
    |> Enum.reduce_while([], fn chunk, acc ->
      case simd_batch(seg, dir, chunk) do
        nil -> {:halt, nil}
        found -> {:cont, acc ++ found}
      end
    end)
  end

  defp simd_batch(seg, dir, fvs) do
    k = length(fvs)
    width = Enum.find(@batch_sizes, &(&1 >= k))
    kernel = if dir == :subsumers, do: :subsumers_batch, else: :subsumed_batch

    with runner when runner != nil <- Kernels.runner(kernel, [{@lanes, width}, {@lanes, seg.cap}]) do
      # The answers of the padding queries are never read.
      pad = List.to_tuple(List.duplicate(0, @lanes))
      qs = soa_binary(Enum.map(fvs ++ List.duplicate(pad, width - k), &{nil, &1}), width)

      mask =
        runner.(qs |> Nx.from_binary(:u16) |> Nx.reshape({@lanes, width}), seg.tensor)
        |> Nx.to_binary()

      for i <- 0..(k - 1), do: mask_ids(mask, i * seg.cap, seg)
    end
  end

  defp mask_ids(mask, offset, seg) do
    for {pos, 1} <- :binary.matches(mask, <<1>>, scope: {offset, seg.cap}),
        slot = pos - offset,
        slot < seg.count,
        do: elem(seg.ids, slot)
  end

  # ---------------------------------------------------------------------------
  # Sealing & merging
  # ---------------------------------------------------------------------------

  # Binary-counter merging: the sealed tail absorbs its predecessor while it holds at
  # least half as many live entries; dead entries are dropped whenever rows are copied.
  defp seal(%__MODULE__{} = index) do
    segments =
      index.segments
      |> Enum.reverse()
      |> absorb(live_rows(Enum.reverse(index.tail), index), index)

    %{index | tail: [], tail_size: 0, segments: segments}
  end

  defp absorb([older | rest] = segments, rows, index) do
    older_rows = live_rows(older.rows, index)

    if length(rows) * 2 >= length(older_rows),
      do: absorb(rest, older_rows ++ rows, index),
      else: Enum.reverse([build_segment(rows, index.backend) | segments])
  end

  defp absorb([], rows, index), do: [build_segment(rows, index.backend)]

  defp live_rows(rows, index), do: Enum.filter(rows, &MapSet.member?(index.members, elem(&1, 0)))

  defp build_segment(rows, backend) do
    count = length(rows)
    cap = NxKernel.bucket(count, @seal)
    ids = rows |> Enum.map(&elem(&1, 0)) |> List.to_tuple()

    tensor =
      if backend == :nx_simd do
        rows |> soa_binary(cap) |> Nx.from_binary(:u16) |> Nx.reshape({@lanes, cap})
      end

    %{rows: rows, ids: ids, count: count, cap: cap, tensor: tensor}
  end

  defp soa_binary(rows, cap) do
    pad = (cap - length(rows)) * 2

    for lane <- 0..(@lanes - 1), into: <<>> do
      column = for {_, fv} <- rows, into: <<>>, do: <<elem(fv, lane)::16-native>>
      <<column::binary, 0::size(pad)-unit(8)>>
    end
  end

  defp pack_fv({v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15}) do
    <<v0::16-native, v1::16-native, v2::16-native, v3::16-native, v4::16-native, v5::16-native,
      v6::16-native, v7::16-native, v8::16-native, v9::16-native, v10::16-native, v11::16-native,
      v12::16-native, v13::16-native, v14::16-native, v15::16-native>>
  end

  defp pack_fvs(fvs) do
    for fv <- fvs, into: <<>>, do: pack_fv(fv)
  end
end
