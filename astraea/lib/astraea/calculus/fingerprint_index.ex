defmodule Astraea.Calculus.FingerprintIndex do
  @moduledoc """
  Higher-order fingerprint indexing (Schulz, "Fingerprint Indexing for Paramodulation
  and Rewriting", IJCAR 2012) for retrieving unification and matching partners.

  A fingerprint samples a term at eight positions of its spine view
  (`Astraea.Calculus.Terms.view/2`, arguments numbered from 0):

      e, 0, 1, 2, 0.0, 0.1, 1.0, 1.1

  This is Schulz's `FP8` shape. Literal atoms are dominated by `p a b`, `s = t`,
  `~ (s = t)` and connective nests, whose distinguishing symbols sit at depth two
  (`f` in `f(x) = g(y)` is at `0`, its arguments at `0.0`, `0.1`); deeper samples
  rarely reject more candidates but cost a full fingerprint lane each.

  Every sample is an integer feature:

    * `0` (N): the position does not exist and cannot be created by instantiation
      (its parent is rigid with fewer arguments),
    * `1` (V): a free variable or flexible head `F @ ...` sits here,
    * `2` (B): the position lies below a variable or below a lambda,
    * `3` (L): a lambda abstraction (unifies with any term of arrow type by eta),
    * `>= 4`: a rigid head, i.e. a constant, Skolem, combinator, de Bruijn variable
      (one class per index and type) or a connective (`=` and `!` per type, `~`, `|`).

  Terms are sampled in beta-eta normal form. Only a rigid head clash, a rigid head
  against N, or a variable against N can reject a pair, so the unification filter
  never drops a unifiable pair. The stricter matching table (pattern against
  target, target variables are constants) additionally rejects a rigid pattern head
  against a target variable.

  The compatibility test is a 5 x 5 class table lookup per position, ANDed over the
  positions (`compat_kernel/3`). Rows are stored in a Structure-of-Arrays layout (one
  binary lane per position) so that the whole index can be checked against a batch
  of queries with one integer `Nx` graph compiled by `NxSimd.Compiler`. Without Nx
  (or below `:nx_min_rows`) the identical table is evaluated in plain Elixir.

  The index is incremental: inserts append to the lanes (amortized O(1)), deletes
  are tombstones that are filtered from query results.
  """

  alias Astraea.Arena
  alias Astraea.Calculus.Terms
  alias Astraea.Native
  alias Astraea.NxKernel

  @positions [[], [0], [1], [2], [0, 0], [0, 1], [1, 0], [1, 1]]
  @width length(@positions)
  @native_min_rows 16

  @n 0
  @v 1
  @b 2
  @l 3
  @not_code 5
  @or_code 6

  # Class tables indexed by `5 * class(query) + class(target)` with
  # `class(x) = min(x, 4)`; entry 24 (rigid vs rigid) additionally needs equal codes.
  #                 N  V  B  L  S
  @unify_table [1, 0, 1, 0, 0] ++
                 [0, 1, 1, 1, 1] ++
                 [1, 1, 1, 1, 1] ++
                 [0, 1, 1, 1, 1] ++
                 [0, 1, 1, 1, 1]
  @match_table [1, 0, 1, 0, 0] ++
                 [0, 1, 1, 1, 1] ++
                 [1, 1, 1, 1, 1] ++
                 [0, 1, 1, 1, 1] ++
                 [0, 0, 1, 1, 1]

  @unify_table_tuple List.to_tuple(@unify_table)
  @match_table_tuple List.to_tuple(@match_table)

  defstruct lanes: List.duplicate(<<>>, @width),
            rows: %{},
            payloads: %{},
            dead: MapSet.new(),
            size: 0,
            native_ref: nil

  @type mode :: :unify | :match
  @type fingerprint :: tuple()
  @type t :: %__MODULE__{}

  @spec new() :: t()
  def new do
    if native_available?() do
      %__MODULE__{native_ref: Native.nif_fp_table_new()}
    else
      %__MODULE__{}
    end
  end

  @doc "Number of sample positions per fingerprint."
  @spec width() :: pos_integer()
  def width, do: @width

  @doc "The class table of `mode` as a flat list of 25 `0 | 1` entries."
  @spec table(mode()) :: [0 | 1]
  def table(:unify), do: @unify_table
  def table(:match), do: @match_table

  # ---------------------------------------------------------------------------
  # Fingerprints
  # ---------------------------------------------------------------------------

  @doc """
  Samples `term_id` (beta-eta normal) at the fingerprint positions.
  """
  @spec fingerprint(Arena.t(), Arena.term_id()) :: fingerprint()
  def fingerprint(%Arena{native: ref}, term_id) when not is_nil(ref) do
    Native.nif_arena_fingerprint(ref, term_id)
  end

  def fingerprint(%Arena{} = arena, term_id) do
    @positions
    |> Enum.map(&sample(arena, term_id, &1))
    |> List.to_tuple()
  end

  defp sample(arena, term_id, []), do: code(arena, Terms.view(arena, term_id))

  defp sample(arena, term_id, [i | rest]) do
    case Terms.view(arena, term_id) do
      {:rigid, _head, children} ->
        case Enum.at(children, i) do
          {child, _shift} -> sample(arena, child, rest)
          nil -> @n
        end

      _flex_or_lambda ->
        @b
    end
  end

  defp code(_arena, {:flex, _, _}), do: @v
  defp code(_arena, {:lam, _, _}), do: @l
  defp code(_arena, {:rigid, :not, _}), do: @not_code
  defp code(_arena, {:rigid, :or, _}), do: @or_code
  defp code(_arena, {:rigid, {:sym, id}, _}), do: 8 + 4 * id
  defp code(_arena, {:rigid, {:eq, ty}, _}), do: 9 + 4 * ty
  defp code(_arena, {:rigid, {:forall, ty}, _}), do: 10 + 4 * ty

  @doc """
  Plain-Elixir compatibility test of a query fingerprint against a stored one.
  """
  @spec compatible?(mode(), fingerprint(), fingerprint()) :: boolean()
  def compatible?(mode, query, target), do: compatible_fp?(table_tuple(mode), query, target)

  @compile {:inline, feature_ok?: 3, class: 1}

  defp compatible_fp?(table, {q0, q1, q2, q3, q4, q5, q6, q7}, {t0, t1, t2, t3, t4, t5, t6, t7}) do
    feature_ok?(table, q0, t0) and
      feature_ok?(table, q1, t1) and
      feature_ok?(table, q2, t2) and
      feature_ok?(table, q3, t3) and
      feature_ok?(table, q4, t4) and
      feature_ok?(table, q5, t5) and
      feature_ok?(table, q6, t6) and
      feature_ok?(table, q7, t7)
  end

  defp feature_ok?(_table, v, v), do: true
  defp feature_ok?(_table, qv, tv) when qv >= 4 and tv >= 4, do: false
  defp feature_ok?(table, qv, tv), do: elem(table, 5 * class(qv) + class(tv)) == 1

  defp class(v) when v < 4, do: v
  defp class(_v), do: 4

  defp table_tuple(:unify), do: @unify_table_tuple
  defp table_tuple(:match), do: @match_table_tuple

  # ---------------------------------------------------------------------------
  # Incremental index
  # ---------------------------------------------------------------------------

  @doc "Adds `term_id` with `payload`; returns the index and the new row slot."
  @spec insert(t(), Arena.t(), Arena.term_id(), term()) :: {t(), non_neg_integer()}
  def insert(%__MODULE__{} = index, %Arena{} = arena, term_id, payload) do
    fp = fingerprint(arena, term_id)
    slot = index.size

    native_ref =
      case index.native_ref do
        nil ->
          nil

        ref ->
          {new_ref, _new_len} = Native.nif_fp_table_push(ref, slot, pack_fp(fp))
          new_ref
      end

    index = %{
      index
      | rows: Map.put(index.rows, slot, fp),
        payloads: Map.put(index.payloads, slot, payload),
        size: slot + 1,
        native_ref: native_ref
    }

    {index, slot}
  end

  @doc "Tombstones every row whose payload satisfies `fun`."
  @spec delete_where(t(), (term() -> boolean())) :: t()
  def delete_where(%__MODULE__{} = index, fun) do
    {dead, payloads} =
      Enum.reduce(index.payloads, {index.dead, index.payloads}, fn {slot, payload}, {d, p} ->
        if fun.(payload) do
          {MapSet.put(d, slot), Map.delete(p, slot)}
        else
          {d, p}
        end
      end)

    %{index | dead: dead, payloads: payloads}
  end

  @doc "Number of live rows."
  @spec live_count(t()) :: non_neg_integer()
  def live_count(%__MODULE__{} = index), do: map_size(index.payloads)

  @doc """
  For each query fingerprint returns the payloads of all live rows compatible with
  it under `mode`. Options: `:backend` (`:auto | :native | :elixir | :nx`),
  `:native_min_rows` (default 16), and `:nx_min_rows` (default 1024) for `:auto`.
  """
  @spec query(t(), [fingerprint()], mode(), keyword()) :: [[term()]]
  def query(%__MODULE__{} = index, queries, mode, opts \\ []) do
    case backend(index, queries, opts) do
      :native -> query_native(index, queries, mode)
      :nx -> query_nx(index, queries, mode)
      :elixir -> query_elixir(index, queries, mode)
    end
  end

  defp backend(index, queries, opts) do
    case Keyword.get(opts, :backend, :auto) do
      :auto ->
        cond do
          index.native_ref != nil and queries != [] and
              index.size >= Keyword.get(opts, :native_min_rows, @native_min_rows) ->
            :native

          nx_available?() and queries != [] and
              index.size >= Keyword.get(opts, :nx_min_rows, 1024) ->
            :nx

          true ->
            :elixir
        end

      other ->
        other
    end
  end

  defp query_native(_index, [], _mode), do: []

  defp query_native(%__MODULE__{payloads: payloads}, queries, _mode)
       when map_size(payloads) == 0 do
    List.duplicate([], length(queries))
  end

  defp query_native(%__MODULE__{native_ref: nil} = index, queries, mode) do
    query_elixir(index, queries, mode)
  end

  defp query_native(
         %__MODULE__{native_ref: ref, size: size, payloads: payloads},
         queries,
         mode
       ) do
    queries_bin = pack_fps(queries)
    slot_lists = Native.nif_fp_table_query(ref, size, mode, queries_bin)

    if map_size(payloads) == size do
      Enum.map(slot_lists, &map_all_payloads(&1, payloads))
    else
      Enum.map(slot_lists, &map_live_payloads(&1, payloads))
    end
  end

  defp map_all_payloads([], _payloads), do: []

  defp map_all_payloads([slot | rest], payloads),
    do: [Map.fetch!(payloads, slot) | map_all_payloads(rest, payloads)]

  defp map_live_payloads([], _payloads), do: []

  defp map_live_payloads([slot | rest], payloads) do
    case Map.fetch(payloads, slot) do
      {:ok, payload} -> [payload | map_live_payloads(rest, payloads)]
      :error -> map_live_payloads(rest, payloads)
    end
  end

  defp pack_fp({f0, f1, f2, f3, f4, f5, f6, f7}) do
    <<f0::32-signed-native, f1::32-signed-native, f2::32-signed-native, f3::32-signed-native,
      f4::32-signed-native, f5::32-signed-native, f6::32-signed-native, f7::32-signed-native>>
  end

  defp pack_fps(fps) do
    for fp <- fps, into: <<>>, do: pack_fp(fp)
  end

  defp query_elixir(%__MODULE__{payloads: payloads}, queries, _mode)
       when map_size(payloads) == 0 do
    Enum.map(queries, fn _ -> [] end)
  end

  defp query_elixir(%__MODULE__{payloads: payloads, rows: rows}, queries, mode) do
    table = table_tuple(mode)

    Enum.map(queries, fn q ->
      for {slot, payload} <- payloads,
          compatible_fp?(table, q, Map.fetch!(rows, slot)),
          do: payload
    end)
  end

  @doc "Returns true iff the native Rustler SIMD fingerprint table NIF is loaded."
  @spec native_available?() :: boolean()
  def native_available? do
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
    if Code.ensure_loaded?(Native) and function_exported?(Native, :nif_fp_table_new, 0) do
      try do
        _ref = Native.nif_fp_table_new()
        true
      rescue
        ErlangError -> false
      end
    else
      false
    end
  end

  @doc "Returns true iff `NxSimd` kernels can run (`Astraea.NxKernel.available?/0`)."
  @spec nx_available?() :: boolean()
  def nx_available?, do: Code.ensure_loaded?(Nx) and NxKernel.available?()

  if Code.ensure_loaded?(Nx) do
    @doc """
    Integer `Nx` compatibility kernel: `queries` `{q, 8}` (`:s32`), `table` `{25}`
    (`:u8`), `targets` SoA `{8, n}` (`:s32`) to a `{q, n}` `:u8` mask. Each position
    is one fused table lookup (`Nx.take`) and equality test.
    """
    def compat_kernel(queries, table, targets) do
      {q, width} = Nx.shape(queries)
      {^width, n} = Nx.shape(targets)

      Enum.reduce(0..(width - 1), Nx.broadcast(Nx.tensor(1, type: :u8), {q, n}), fn pos, acc ->
        qv = queries |> Nx.slice([0, pos], [q, 1])
        tv = targets |> Nx.slice([pos, 0], [1, n])
        idx = Nx.add(Nx.multiply(Nx.clip(qv, 0, 4), 5), Nx.clip(tv, 0, 4))
        rigid_ok = Nx.logical_or(Nx.equal(qv, tv), Nx.not_equal(idx, 24))
        Nx.logical_and(acc, Nx.logical_and(Nx.take(table, idx), rigid_ok))
      end)
    end

    # Until the runner for this padded shape is compiled the Elixir path answers.
    defp query_nx(index, queries, mode) do
      cap = NxKernel.bucket(index.size, 1024)
      qcap = NxKernel.bucket(length(queries), 8)

      case runner(qcap, cap) do
        nil -> query_elixir(index, queries, mode)
        runner -> run_nx(runner, index, queries, mode, cap, qcap)
      end
    end

    defp run_nx(runner, index, queries, mode, cap, qcap) do
      targets =
        index.rows
        |> build_targets_binary(index.size, cap)
        |> Nx.from_binary(:s32)
        |> Nx.reshape({@width, cap})

      q_rows =
        Enum.map(queries, &Tuple.to_list/1) ++
          List.duplicate(List.duplicate(@n, @width), qcap - length(queries))

      q_tensor = Nx.tensor(q_rows, type: :s32)
      t_tensor = Nx.tensor(table(mode), type: :u8)

      runner.(q_tensor, t_tensor, targets)
      |> Nx.to_binary()
      |> mask_rows(cap)
      |> Enum.take(length(queries))
      |> Enum.map(fn row ->
        for slot <- row, slot < index.size, {:ok, p} <- [Map.fetch(index.payloads, slot)], do: p
      end)
    end

    defp build_targets_binary(rows, size, cap) do
      pad =
        case cap - size do
          0 -> <<>>
          k -> :binary.copy(<<@n::32-signed-little>>, k)
        end

      fps = collect_fps(rows, size - 1, [])

      for pos <- 0..(@width - 1), into: <<>> do
        lane = for fp <- fps, into: <<>>, do: <<elem(fp, pos)::32-signed-little>>
        <<lane::binary, pad::binary>>
      end
    end

    defp collect_fps(_rows, -1, acc), do: acc

    defp collect_fps(rows, slot, acc),
      do: collect_fps(rows, slot - 1, [Map.fetch!(rows, slot) | acc])

    defp mask_rows(bin, cap) do
      for <<row::binary-size(^cap) <- bin>> do
        for {slot, 1} <- :binary.matches(row, <<1>>), do: slot
      end
    end

    # One compiled runner per padded shape (`Astraea.NxKernel` cache).
    defp runner(q, n) do
      NxKernel.runner(&compat_kernel/3, [
        Nx.template({q, @width}, :s32),
        Nx.template({25}, :u8),
        Nx.template({@width, n}, :s32)
      ])
    end
  else
    defp query_nx(index, queries, mode), do: query_elixir(index, queries, mode)
  end
end
