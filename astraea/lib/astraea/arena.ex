defmodule Astraea.Arena do
  @moduledoc """
  Layer 2 Canonical Flat Logic IR (u32-indexed hash-consed arena) for monomorphic THF0.

  Matches the binary node layout defined in `Notes/master_thesis_proposal.md`:
  `<<tag::8, flags::8, type_id::16, left::32, right::32>>` (12 bytes/node),
  supporting:
    1. Spine / de Bruijn higher-order terms with reference beta-eta normalization,
    2. Binder-free typed combinator lowering (S, K, I, B, C) and reduction,
    3. Content-addressed Skolem symbol derivation (`skolem_hash/2`),
    4. Free-variable substitution (`subst_fvar/3`), one-way pattern matching (`match_pattern/4`),
       and higher-order pattern/syntactic unification (`unify/4`), and
    5. Reference Knuth-Bendix Ordering (`kbo_compare/3`) & Feature Vector (`feature_vector/2`).
  """

  import Bitwise

  alias Astraea.Native

  @type type_id :: non_neg_integer()
  @type term_id :: non_neg_integer()
  @type subst :: %{non_neg_integer() => term_id()}

  # Built-in base types
  @ty_o 0
  @ty_i 1

  # Node tags (u8) — kept identical between Elixir Layer 2 and Rust Layer 4 NIF
  @tag_const 1
  @tag_bvar 2
  @tag_fvar 3
  @tag_app 4
  @tag_lam 5
  @tag_eq 6
  @tag_not 7
  @tag_or 8
  @tag_forall 9
  @tag_skolem 10
  @tag_comb 11

  # Combinator IDs for binder-free lowering (S, K, I, B, C)
  @comb_s 1
  @comb_k 2
  @comb_i 3
  @comb_b 4
  @comb_c 5

  # Entries in the `memoize/3` cache before it is dropped (about 60 bytes each)
  @max_memo_entries 250_000

  # Node flag bits (u8):
  #   bits 0..2: has_bvar (0x01), has_fvar (0x02), has_skolem (0x04)
  #   bits 3..7: 5-bit saturating `loose_depth` (0..31), equal to
  #              `max_loose_bvar + 1` (0 if closed, 1..30 exact, 31 saturated
  #              >= 30 -> fall back to exact DAG traversal).
  @flag_has_bvar 0x01
  @flag_has_fvar 0x02
  @flag_has_skolem 0x04
  @flag_low_mask 0x07
  @loose_depth_mask 0xF8
  @loose_depth_cap 31
  @loose_depth_cap_shifted 248

  # Maximum nested `@tag_eq` orientation flips in `match_pattern/4` (`2^8 = 256`
  # orientations), preventing exponential backtracking on failing deep `=` terms.
  @match_eq_flip_depth 8

  defstruct types: %{
              :o => @ty_o,
              :i => @ty_i
            },
            type_table: %{
              @ty_o => :o,
              @ty_i => :i
            },
            next_type_id: 2,
            nodes: %{},
            node_index: %{},
            symbols: %{},
            symbol_names: %{},
            next_symbol_id: 1,
            memo: %{},
            norm_memo: %{},
            # `{weight, free-variable multiset}` per node, see `term_weight_and_vars/2`.
            kbo_meta: %{},
            # Optional worker-private Rustler `ResourceArc<Mutex<NativeArena>>`.
            # `nil` in pure-Elixir mode (Lowering, Clausifier, ETS cache, ProofChecker, tests).
            native: nil

  @type t :: %__MODULE__{}

  @spec new() :: t()
  def new do
    arena = %__MODULE__{}
    {arena, _} = mk_const(arena, "$true", :o)
    {arena, _} = mk_const(arena, "$false", :o)
    arena
  end

  @doc "Returns true iff `arena` is backed by a worker-private native Rustler arena."
  @spec native?(t()) :: boolean()
  def native?(%__MODULE__{native: ref}), do: not is_nil(ref)

  @doc """
  Uploads a pure-Elixir `%Arena{}` into a worker-private Rustler
  `ResourceArc<Mutex<NativeArena>>`. Idempotent if already native.
  """
  @spec to_native(t()) :: t()
  def to_native(%__MODULE__{native: ref} = arena) when not is_nil(ref), do: arena

  def to_native(%__MODULE__{} = arena) do
    nodes_bin = to_flat_binary(arena)

    types_list =
      if arena.next_type_id == 0 do
        []
      else
        for id <- 0..(arena.next_type_id - 1), do: Map.fetch!(arena.type_table, id)
      end

    symbols_list =
      if arena.next_symbol_id <= 1 do
        []
      else
        for id <- 1..(arena.next_symbol_id - 1), do: Map.fetch!(arena.symbol_names, id)
      end

    ref = Native.nif_arena_from_elixir(nodes_bin, types_list, symbols_list)

    %{
      arena
      | nodes: %{},
        node_index: %{},
        memo: %{},
        norm_memo: %{},
        kbo_meta: %{},
        native: ref
    }
  end

  @doc """
  Exports a native-backed `%Arena{}` back into a 100% pure-Elixir `%Arena{native: nil}`
  so `Astraea.ProofChecker.verify_refutation/2` and callers inspect pure Elixir data.
  Idempotent if already pure Elixir.
  """
  @spec to_elixir(t()) :: t()
  def to_elixir(%__MODULE__{native: nil} = arena), do: arena

  def to_elixir(%__MODULE__{native: ref}) do
    {nodes_bin, types_list, symbols_list} = Native.nif_arena_to_elixir(ref)
    {nodes_pairs, index_pairs} = decode_flat_nodes(nodes_bin, 0, [], [])

    {types_pairs, type_table_pairs, next_type_id} =
      Enum.reduce(types_list, {[], [], 0}, fn td, {ts, tt, id} ->
        {[{td, id} | ts], [{id, td} | tt], id + 1}
      end)

    {syms_pairs, sym_names_pairs, next_sym_id} =
      Enum.reduce(symbols_list, {[], [], 1}, fn name, {ss, sn, id} ->
        {[{name, id} | ss], [{id, name} | sn], id + 1}
      end)

    %__MODULE__{
      types: :maps.from_list(types_pairs),
      type_table: :maps.from_list(type_table_pairs),
      next_type_id: next_type_id,
      nodes: :maps.from_list(nodes_pairs),
      node_index: :maps.from_list(index_pairs),
      symbols: :maps.from_list(syms_pairs),
      symbol_names: :maps.from_list(sym_names_pairs),
      next_symbol_id: next_sym_id,
      memo: %{},
      norm_memo: %{},
      kbo_meta: %{},
      native: nil
    }
  end

  defp decode_flat_nodes(<<>>, _id, nodes_acc, idx_acc), do: {nodes_acc, idx_acc}

  defp decode_flat_nodes(
         <<tag::8, flags::8, ty::16-big, left::32-big, right::32-big, rest::binary>>,
         id,
         nodes_acc,
         idx_acc
       ) do
    node = {tag, flags, ty, left, right}
    decode_flat_nodes(rest, id + 1, [{id, node} | nodes_acc], [{node, id} | idx_acc])
  end

  @doc "Returns the number of interned term nodes."
  @spec node_count(t()) :: non_neg_integer()
  def node_count(%__MODULE__{native: nil, nodes: nodes}), do: map_size(nodes)
  def node_count(%__MODULE__{native: ref}), do: Native.nif_arena_node_count(ref)

  @doc """
  Syncs any newly interned types/symbols from a native arena into the Elixir
  read-through caches (`types`, `type_table`, `symbols`, `symbol_names`).
  No-op when pure Elixir or when no new types/symbols were created in Rust.
  """
  @spec sync_meta(t()) :: t()
  def sync_meta(%__MODULE__{native: nil} = arena), do: arena

  def sync_meta(%__MODULE__{native: ref} = arena) do
    case Native.nif_arena_sync_meta(ref, arena.next_type_id, arena.next_symbol_id) do
      :ok ->
        arena

      {:sync, new_types, new_syms} ->
        {types, type_table, next_ty} =
          Enum.reduce(
            new_types,
            {arena.types, arena.type_table, arena.next_type_id},
            fn {id, td}, {ts, tt, nt} ->
              {Map.put(ts, td, id), Map.put(tt, id, td), max(nt, id + 1)}
            end
          )

        {symbols, symbol_names, next_sym} =
          Enum.reduce(
            new_syms,
            {arena.symbols, arena.symbol_names, arena.next_symbol_id},
            fn {id, name}, {ss, sn, ns} ->
              {Map.put(ss, name, id), Map.put(sn, id, name), max(ns, id + 1)}
            end
          )

        %{
          arena
          | types: types,
            type_table: type_table,
            next_type_id: next_ty,
            symbols: symbols,
            symbol_names: symbol_names,
            next_symbol_id: next_sym
        }
    end
  end

  @doc "Looks up the type definition for `ty_id` (read-through for native arenas)."
  @spec type_def(t(), type_id()) :: term()
  def type_def(%__MODULE__{type_table: tt, native: nil}, ty_id), do: Map.get(tt, ty_id)

  def type_def(%__MODULE__{type_table: tt, native: ref}, ty_id) do
    case tt do
      %{^ty_id => def_} -> def_
      _ -> Native.nif_arena_type_def(ref, ty_id)
    end
  end

  @doc "Looks up the symbol name for `sym_id` (read-through for native arenas)."
  @spec symbol_name(t(), non_neg_integer(), term()) :: term()
  def symbol_name(arena, sym_id, default \\ nil)

  def symbol_name(%__MODULE__{symbol_names: sn, native: nil}, sym_id, default),
    do: Map.get(sn, sym_id, default)

  def symbol_name(%__MODULE__{symbol_names: sn, native: ref}, sym_id, default) do
    case sn do
      %{^sym_id => name} ->
        name

      _ ->
        case Native.nif_arena_symbol_name(ref, sym_id) do
          nil -> default
          name -> name
        end
    end
  end

  @doc "Returns true iff base type `{:base, name}` has been interned."
  @spec has_base_type?(t(), String.t()) :: boolean()
  def has_base_type?(%__MODULE__{types: types}, name) when is_binary(name),
    do: Map.has_key?(types, {:base, name})

  @spec ty_o() :: type_id()
  def ty_o, do: @ty_o

  @spec ty_i() :: type_id()
  def ty_i, do: @ty_i

  @doc """
  Interns a monomorphic HOL type (`:o`, `:i`, `{:base, name}`, or `{:arrow, dom_id, cod_id}`).
  """
  @spec intern_type(t(), term()) :: {t(), type_id()}
  def intern_type(%__MODULE__{} = arena, :o), do: {arena, @ty_o}
  def intern_type(%__MODULE__{} = arena, :i), do: {arena, @ty_i}

  def intern_type(%__MODULE__{native: ref} = arena, {:arrow, dom, cod}) when not is_nil(ref) do
    {arena, dom_id} = intern_type(arena, dom)
    {arena, cod_id} = intern_type(arena, cod)
    key = {:arrow, dom_id, cod_id}

    case arena.types do
      %{^key => id} ->
        {arena, id}

      _ ->
        id = Native.nif_arena_intern_type(ref, key)

        arena = %{
          arena
          | types: Map.put(arena.types, key, id),
            type_table: Map.put(arena.type_table, id, key),
            next_type_id: if(id == arena.next_type_id, do: id + 1, else: arena.next_type_id)
        }

        {arena, id}
    end
  end

  def intern_type(%__MODULE__{} = arena, {:arrow, dom, cod}) do
    {arena, dom_id} = intern_type(arena, dom)
    {arena, cod_id} = intern_type(arena, cod)
    key = {:arrow, dom_id, cod_id}

    case Map.fetch(arena.types, key) do
      {:ok, id} ->
        {arena, id}

      :error ->
        id = arena.next_type_id

        arena = %{
          arena
          | types: Map.put(arena.types, key, id),
            type_table: Map.put(arena.type_table, id, key),
            next_type_id: id + 1
        }

        {arena, id}
    end
  end

  def intern_type(%__MODULE__{native: ref} = arena, {:base, name})
      when is_binary(name) and not is_nil(ref) do
    key = {:base, name}

    case arena.types do
      %{^key => id} ->
        {arena, id}

      _ ->
        id = Native.nif_arena_intern_type(ref, key)

        arena = %{
          arena
          | types: Map.put(arena.types, key, id),
            type_table: Map.put(arena.type_table, id, key),
            next_type_id: if(id == arena.next_type_id, do: id + 1, else: arena.next_type_id)
        }

        {arena, id}
    end
  end

  def intern_type(%__MODULE__{} = arena, {:base, name}) when is_binary(name) do
    key = {:base, name}

    case Map.fetch(arena.types, key) do
      {:ok, id} ->
        {arena, id}

      :error ->
        id = arena.next_type_id

        arena = %{
          arena
          | types: Map.put(arena.types, key, id),
            type_table: Map.put(arena.type_table, id, key),
            next_type_id: id + 1
        }

        {arena, id}
    end
  end

  def intern_type(%__MODULE__{} = arena, type_id) when is_integer(type_id) do
    {arena, type_id}
  end

  @spec type_of(t(), term_id()) :: type_id()
  def type_of(%__MODULE__{native: nil, nodes: nodes}, term_id) do
    elem(Map.fetch!(nodes, term_id), 2)
  end

  def type_of(%__MODULE__{native: ref}, term_id) do
    elem(Native.nif_arena_get_node(ref, term_id), 2)
  end

  @doc """
  Encodes a single 12-byte arena node: `<<tag::8, flags::8, type_id::16, left::32, right::32>>`.
  """
  @spec encode_node(
          non_neg_integer(),
          non_neg_integer(),
          type_id(),
          non_neg_integer(),
          non_neg_integer()
        ) ::
          <<_::96>>
  def encode_node(tag, flags, type_id, left, right) do
    <<tag::8, flags::8, type_id::16-big, left::32-big, right::32-big>>
  end

  @spec decode_node(<<_::96>>) ::
          {non_neg_integer(), non_neg_integer(), type_id(), non_neg_integer(), non_neg_integer()}
  def decode_node(<<tag::8, flags::8, type_id::16-big, left::32-big, right::32-big>>) do
    {tag, flags, type_id, left, right}
  end

  # `nodes` holds decoded tuples, so callers iterating it get them unchanged.
  def decode_node({_tag, _flags, _type_id, _left, _right} = node), do: node

  @doc """
  Hash-conses a node into the arena, returning `{arena, term_id}` in O(1). Nodes are
  stored decoded, as `{tag, flags, type_id, left, right}`, because `get_node/2` is the
  hottest call in the prover; `to_flat_binary/1` packs them into the 12-byte layout.
  """
  @spec intern_node(
          t(),
          non_neg_integer(),
          non_neg_integer(),
          type_id(),
          non_neg_integer(),
          non_neg_integer()
        ) ::
          {t(), term_id()}
  def intern_node(
        %__MODULE__{native: ref} = arena,
        tag,
        flags,
        type_id,
        left,
        right
      )
      when not is_nil(ref) do
    {arena, Native.nif_arena_intern_node(ref, tag, flags, type_id, left, right)}
  end

  def intern_node(
        %__MODULE__{nodes: nodes, node_index: idx, kbo_meta: meta} = arena,
        tag,
        flags,
        type_id,
        left,
        right
      ) do
    node = {tag, flags, type_id, left, right}

    case idx do
      %{^node => id} ->
        {arena, id}

      _ ->
        id = map_size(nodes)

        arena = %{
          arena
          | nodes: Map.put(nodes, id, node),
            node_index: Map.put(idx, node, id),
            kbo_meta: Map.put(meta, id, node_kbo_meta(arena, meta, node))
        }

        {arena, id}
    end
  end

  @spec intern_symbol(t(), String.t()) :: {t(), non_neg_integer()}
  def intern_symbol(%__MODULE__{native: ref} = arena, name)
      when is_binary(name) and not is_nil(ref) do
    case arena.symbols do
      %{^name => sym_id} ->
        {arena, sym_id}

      _ ->
        sym_id = Native.nif_arena_intern_symbol(ref, name)

        arena = %{
          arena
          | symbols: Map.put(arena.symbols, name, sym_id),
            symbol_names: Map.put(arena.symbol_names, sym_id, name),
            next_symbol_id:
              if(sym_id == arena.next_symbol_id, do: sym_id + 1, else: arena.next_symbol_id)
        }

        {arena, sym_id}
    end
  end

  def intern_symbol(%__MODULE__{} = arena, name) when is_binary(name) do
    case Map.fetch(arena.symbols, name) do
      {:ok, sym_id} ->
        {arena, sym_id}

      :error ->
        sym_id = arena.next_symbol_id

        arena = %{
          arena
          | symbols: Map.put(arena.symbols, name, sym_id),
            symbol_names: Map.put(arena.symbol_names, sym_id, name),
            next_symbol_id: sym_id + 1
        }

        {arena, sym_id}
    end
  end

  @doc "Looks up an already-interned constant term_id without allocating."
  @spec lookup_const(t(), String.t(), term()) :: term_id() | nil
  def lookup_const(%__MODULE__{native: ref}, name, ty) when not is_nil(ref) do
    Native.nif_arena_lookup_const(ref, name, ty)
  end

  def lookup_const(%__MODULE__{} = arena, name, ty) do
    with {:ok, ty_id} <- if(is_integer(ty), do: {:ok, ty}, else: Map.fetch(arena.types, ty)),
         {:ok, sym_id} <- Map.fetch(arena.symbols, name) do
      Map.get(arena.node_index, {@tag_const, 0, ty_id, sym_id, 0})
    else
      _ -> nil
    end
  end

  @spec mk_const(t(), String.t(), term()) :: {t(), term_id()}
  def mk_const(%__MODULE__{native: ref} = arena, name, ty) when not is_nil(ref) do
    {arena, Native.nif_arena_mk_const(ref, name, ty)}
  end

  def mk_const(%__MODULE__{} = arena, name, ty) do
    {arena, ty_id} = intern_type(arena, ty)
    {arena, sym_id} = intern_symbol(arena, name)
    intern_node(arena, @tag_const, 0, ty_id, sym_id, 0)
  end

  @spec mk_bvar(t(), non_neg_integer(), term()) :: {t(), term_id()}
  def mk_bvar(%__MODULE__{native: ref} = arena, de_bruijn_idx, ty)
      when de_bruijn_idx >= 0 and not is_nil(ref) do
    {arena, Native.nif_arena_mk_bvar(ref, de_bruijn_idx, ty)}
  end

  def mk_bvar(%__MODULE__{} = arena, de_bruijn_idx, ty) when de_bruijn_idx >= 0 do
    {arena, ty_id} = intern_type(arena, ty)
    ld = if de_bruijn_idx < 30, do: de_bruijn_idx + 1, else: @loose_depth_cap
    intern_node(arena, @tag_bvar, bor(@flag_has_bvar, bsl(ld, 3)), ty_id, de_bruijn_idx, 0)
  end

  @spec mk_fvar(t(), non_neg_integer(), term()) :: {t(), term_id()}
  def mk_fvar(%__MODULE__{native: ref} = arena, var_id, ty)
      when var_id >= 0 and not is_nil(ref) do
    {arena, Native.nif_arena_mk_fvar(ref, var_id, ty)}
  end

  def mk_fvar(%__MODULE__{} = arena, var_id, ty) when var_id >= 0 do
    {arena, ty_id} = intern_type(arena, ty)
    intern_node(arena, @tag_fvar, @flag_has_fvar, ty_id, var_id, 0)
  end

  @spec mk_app(t(), term_id(), term_id()) :: {t(), term_id()}
  def mk_app(%__MODULE__{native: ref} = arena, fun_id, arg_id) when not is_nil(ref) do
    {arena, Native.nif_arena_mk_app(ref, fun_id, arg_id)}
  end

  def mk_app(%__MODULE__{nodes: nodes, type_table: type_table} = arena, fun_id, arg_id) do
    {_, f_flags, f_ty, _, _} = Map.fetch!(nodes, fun_id)
    {_, a_flags, a_ty, _, _} = Map.fetch!(nodes, arg_id)

    case Map.fetch!(type_table, f_ty) do
      {:arrow, ^a_ty, ret_ty} ->
        flags = merge_flags(f_flags, a_flags)
        intern_node(arena, @tag_app, flags, ret_ty, fun_id, arg_id)

      other ->
        raise ArgumentError,
              "Type mismatch in application: expected {:arrow, #{a_ty}, _} (#{inspect(type_table[a_ty])}), got #{inspect(other)}"
    end
  end

  @spec mk_lam(t(), term(), term_id()) :: {t(), term_id()}
  def mk_lam(%__MODULE__{native: ref} = arena, var_ty, body_id) when not is_nil(ref) do
    {arena, Native.nif_arena_mk_lam(ref, var_ty, body_id)}
  end

  def mk_lam(%__MODULE__{nodes: nodes} = arena, var_ty, body_id) do
    {arena, dom_id} = intern_type(arena, var_ty)
    {_, b_flags, cod_id, _, _} = Map.fetch!(nodes, body_id)
    {arena, arrow_id} = intern_type(arena, {:arrow, dom_id, cod_id})
    intern_node(arena, @tag_lam, bind_flags(b_flags), arrow_id, dom_id, body_id)
  end

  @spec mk_eq(t(), term_id(), term_id()) :: {t(), term_id()}
  def mk_eq(%__MODULE__{native: ref} = arena, lhs_id, rhs_id) when not is_nil(ref) do
    {arena, Native.nif_arena_mk_eq(ref, lhs_id, rhs_id)}
  end

  def mk_eq(%__MODULE__{nodes: nodes} = arena, lhs_id, rhs_id) do
    {_, l_flags, l_ty, _, _} = Map.fetch!(nodes, lhs_id)
    {_, r_flags, r_ty, _, _} = Map.fetch!(nodes, rhs_id)

    if l_ty != r_ty do
      raise ArgumentError, "Equality type mismatch: #{l_ty} != #{r_ty}"
    end

    intern_node(arena, @tag_eq, merge_flags(l_flags, r_flags), @ty_o, lhs_id, rhs_id)
  end

  @spec mk_not(t(), term_id()) :: {t(), term_id()}
  def mk_not(%__MODULE__{native: ref} = arena, arg_id) when not is_nil(ref) do
    {arena, Native.nif_arena_mk_not(ref, arg_id)}
  end

  def mk_not(%__MODULE__{nodes: nodes} = arena, arg_id) do
    {_, flags, ty_id, _, _} = Map.fetch!(nodes, arg_id)

    if ty_id != @ty_o do
      raise ArgumentError, "Negation expects $o, got type_id #{ty_id}"
    end

    intern_node(arena, @tag_not, flags, @ty_o, arg_id, 0)
  end

  @spec mk_or(t(), term_id(), term_id()) :: {t(), term_id()}
  def mk_or(%__MODULE__{native: ref} = arena, lhs_id, rhs_id) when not is_nil(ref) do
    {arena, Native.nif_arena_mk_or(ref, lhs_id, rhs_id)}
  end

  def mk_or(%__MODULE__{nodes: nodes} = arena, lhs_id, rhs_id) do
    {_, l_flags, l_ty, _, _} = Map.fetch!(nodes, lhs_id)
    {_, r_flags, r_ty, _, _} = Map.fetch!(nodes, rhs_id)

    if l_ty != @ty_o or r_ty != @ty_o do
      raise ArgumentError, "Disjunction expects $o operands"
    end

    intern_node(arena, @tag_or, merge_flags(l_flags, r_flags), @ty_o, lhs_id, rhs_id)
  end

  @spec mk_and(t(), term_id(), term_id()) :: {t(), term_id()}
  def mk_and(%__MODULE__{} = arena, lhs_id, rhs_id) do
    {arena, nl} = mk_not(arena, lhs_id)
    {arena, nr} = mk_not(arena, rhs_id)
    {arena, disj} = mk_or(arena, nl, nr)
    mk_not(arena, disj)
  end

  @spec mk_imp(t(), term_id(), term_id()) :: {t(), term_id()}
  def mk_imp(%__MODULE__{} = arena, lhs_id, rhs_id) do
    {arena, nl} = mk_not(arena, lhs_id)
    mk_or(arena, nl, rhs_id)
  end

  @spec mk_iff(t(), term_id(), term_id()) :: {t(), term_id()}
  def mk_iff(%__MODULE__{} = arena, lhs_id, rhs_id) do
    mk_eq(arena, lhs_id, rhs_id)
  end

  @spec mk_forall(t(), term(), term_id()) :: {t(), term_id()}
  def mk_forall(%__MODULE__{native: ref} = arena, var_ty, body_id) when not is_nil(ref) do
    {arena, Native.nif_arena_mk_forall(ref, var_ty, body_id)}
  end

  def mk_forall(%__MODULE__{nodes: nodes} = arena, var_ty, body_id) do
    {arena, dom_id} = intern_type(arena, var_ty)
    {_, b_flags, cod_id, _, _} = Map.fetch!(nodes, body_id)

    if cod_id != @ty_o do
      raise ArgumentError, "Forall body must have type $o"
    end

    intern_node(arena, @tag_forall, bind_flags(b_flags), @ty_o, dom_id, body_id)
  end

  @compile {:inline, merge_flags: 2, bind_flags: 1}

  defp merge_flags(f1, f2) do
    l1 = band(f1, @loose_depth_mask)
    l2 = band(f2, @loose_depth_mask)
    loose = if l1 >= l2, do: l1, else: l2
    bor(bor(band(f1, @flag_low_mask), band(f2, @flag_low_mask)), loose)
  end

  defp bind_flags(b_flags) do
    b_loose = band(b_flags, @loose_depth_mask)

    if b_loose == 0 or b_loose == @loose_depth_cap_shifted do
      b_flags
    else
      b_flags - 8
    end
  end

  @spec mk_exists(t(), term(), term_id()) :: {t(), term_id()}
  def mk_exists(%__MODULE__{} = arena, var_ty, body_id) do
    {arena, neg_body} = mk_not(arena, body_id)
    {arena, all_neg} = mk_forall(arena, var_ty, neg_body)
    mk_not(arena, all_neg)
  end

  @spec mk_comb(t(), :s | :k | :i | :b | :c, term()) :: {t(), term_id()}
  def mk_comb(%__MODULE__{native: ref} = arena, comb, ty) when not is_nil(ref) do
    comb_id =
      case comb do
        :s -> @comb_s
        :k -> @comb_k
        :i -> @comb_i
        :b -> @comb_b
        :c -> @comb_c
      end

    {arena, Native.nif_arena_mk_comb(ref, comb_id, ty)}
  end

  def mk_comb(%__MODULE__{} = arena, comb, ty) do
    {arena, ty_id} = intern_type(arena, ty)

    comb_id =
      case comb do
        :s -> @comb_s
        :k -> @comb_k
        :i -> @comb_i
        :b -> @comb_b
        :c -> @comb_c
      end

    intern_node(arena, @tag_comb, 0, ty_id, comb_id, 0)
  end

  @spec get_node(t(), term_id()) ::
          {non_neg_integer(), non_neg_integer(), type_id(), non_neg_integer(), non_neg_integer()}
  def get_node(%__MODULE__{native: nil, nodes: nodes}, id), do: Map.fetch!(nodes, id)
  def get_node(%__MODULE__{native: ref}, id), do: Native.nif_arena_get_node(ref, id)

  # ---------------------------------------------------------------------------
  # Reference De Bruijn Shifting, Substitution, and Beta-Eta Normalization
  # ---------------------------------------------------------------------------

  @doc """
  Shifts bound de Bruijn indices >= `cutoff` by `delta` (which may be negative).
  """
  @spec shift(t(), term_id(), integer(), non_neg_integer()) :: {t(), term_id()}
  def shift(%__MODULE__{} = arena, term_id, 0, _cutoff), do: {arena, term_id}

  def shift(%__MODULE__{native: ref} = arena, term_id, delta, cutoff) when not is_nil(ref) do
    {arena, Native.nif_arena_shift(ref, term_id, delta, cutoff)}
  end

  def shift(%__MODULE__{nodes: nodes, memo: memo} = arena, term_id, delta, cutoff) do
    {tag, flags, ty_id, left, right} = Map.fetch!(nodes, term_id)
    ld = bsr(flags, 3)

    if ld < @loose_depth_cap and ld <= cutoff do
      {arena, term_id}
    else
      key = {:shift, term_id, delta, cutoff}

      case memo do
        %{^key => result} ->
          {arena, result}

        _ ->
          {arena, result} = do_shift(arena, term_id, tag, ty_id, left, right, delta, cutoff)
          {%{arena | memo: memo_put(arena.memo, key, result)}, result}
      end
    end
  end

  defp do_shift(arena, term_id, tag, ty_id, left, right, delta, cutoff) do
    case tag do
      @tag_bvar ->
        if left >= cutoff do
          mk_bvar(arena, left + delta, ty_id)
        else
          {arena, term_id}
        end

      @tag_app ->
        {arena, l2} = shift(arena, left, delta, cutoff)
        {arena, r2} = shift(arena, right, delta, cutoff)
        if l2 == left and r2 == right, do: {arena, term_id}, else: mk_app(arena, l2, r2)

      @tag_lam ->
        {arena, b2} = shift(arena, right, delta, cutoff + 1)
        if b2 == right, do: {arena, term_id}, else: mk_lam(arena, left, b2)

      @tag_forall ->
        {arena, b2} = shift(arena, right, delta, cutoff + 1)
        if b2 == right, do: {arena, term_id}, else: mk_forall(arena, left, b2)

      @tag_eq ->
        {arena, l2} = shift(arena, left, delta, cutoff)
        {arena, r2} = shift(arena, right, delta, cutoff)
        if l2 == left and r2 == right, do: {arena, term_id}, else: mk_eq(arena, l2, r2)

      @tag_or ->
        {arena, l2} = shift(arena, left, delta, cutoff)
        {arena, r2} = shift(arena, right, delta, cutoff)
        if l2 == left and r2 == right, do: {arena, term_id}, else: mk_or(arena, l2, r2)

      @tag_not ->
        {arena, l2} = shift(arena, left, delta, cutoff)
        if l2 == left, do: {arena, term_id}, else: mk_not(arena, l2)

      _ ->
        {arena, term_id}
    end
  end

  @doc """
  Substitutes bound variable `bvar_idx` with `replacement_id` inside `body_id`.
  """
  @spec subst_bvar(t(), term_id(), non_neg_integer(), term_id()) :: {t(), term_id()}
  def subst_bvar(%__MODULE__{native: ref} = arena, body_id, bvar_idx, replacement_id)
      when not is_nil(ref) do
    {arena, Native.nif_arena_subst_bvar(ref, body_id, bvar_idx, replacement_id)}
  end

  def subst_bvar(%__MODULE__{nodes: nodes, memo: memo} = arena, body_id, bvar_idx, replacement_id) do
    {tag, flags, ty_id, left, right} = Map.fetch!(nodes, body_id)
    ld = bsr(flags, 3)

    if ld < @loose_depth_cap and ld <= bvar_idx do
      {arena, body_id}
    else
      key = {:subst_bvar, body_id, bvar_idx, replacement_id}

      case memo do
        %{^key => result} ->
          {arena, result}

        _ ->
          {arena, result} =
            do_subst_bvar(arena, body_id, tag, ty_id, left, right, bvar_idx, replacement_id)

          {%{arena | memo: memo_put(arena.memo, key, result)}, result}
      end
    end
  end

  defp do_subst_bvar(arena, body_id, tag, ty_id, left, right, bvar_idx, replacement_id) do
    case tag do
      @tag_bvar ->
        cond do
          left == bvar_idx -> {arena, replacement_id}
          left > bvar_idx -> mk_bvar(arena, left - 1, ty_id)
          true -> {arena, body_id}
        end

      @tag_app ->
        {arena, l2} = subst_bvar(arena, left, bvar_idx, replacement_id)
        {arena, r2} = subst_bvar(arena, right, bvar_idx, replacement_id)
        if l2 == left and r2 == right, do: {arena, body_id}, else: mk_app(arena, l2, r2)

      @tag_lam ->
        {arena, rep_shifted} = shift(arena, replacement_id, 1, 0)
        {arena, b2} = subst_bvar(arena, right, bvar_idx + 1, rep_shifted)
        if b2 == right, do: {arena, body_id}, else: mk_lam(arena, left, b2)

      @tag_forall ->
        {arena, rep_shifted} = shift(arena, replacement_id, 1, 0)
        {arena, b2} = subst_bvar(arena, right, bvar_idx + 1, rep_shifted)
        if b2 == right, do: {arena, body_id}, else: mk_forall(arena, left, b2)

      @tag_eq ->
        {arena, l2} = subst_bvar(arena, left, bvar_idx, replacement_id)
        {arena, r2} = subst_bvar(arena, right, bvar_idx, replacement_id)
        if l2 == left and r2 == right, do: {arena, body_id}, else: mk_eq(arena, l2, r2)

      @tag_or ->
        {arena, l2} = subst_bvar(arena, left, bvar_idx, replacement_id)
        {arena, r2} = subst_bvar(arena, right, bvar_idx, replacement_id)
        if l2 == left and r2 == right, do: {arena, body_id}, else: mk_or(arena, l2, r2)

      @tag_not ->
        {arena, l2} = subst_bvar(arena, left, bvar_idx, replacement_id)
        if l2 == left, do: {arena, body_id}, else: mk_not(arena, l2)

      _ ->
        {arena, body_id}
    end
  end

  @doc """
  Computes the full beta-eta normal form of `term_id` in the pure Elixir Reference Arena.
  """
  @spec beta_eta_norm(t(), term_id()) :: {t(), term_id()}
  def beta_eta_norm(%__MODULE__{native: ref} = arena, term_id) when not is_nil(ref) do
    {arena, Native.nif_arena_beta_eta_norm(ref, term_id)}
  end

  def beta_eta_norm(%__MODULE__{norm_memo: nm, nodes: nodes} = arena, term_id) do
    case nm do
      %{^term_id => norm_id} ->
        {arena, norm_id}

      _ ->
        {tag, _flags, _ty_id, left, right} = Map.fetch!(nodes, term_id)

        if tag in [@tag_app, @tag_lam, @tag_forall, @tag_eq, @tag_or, @tag_not] do
          {arena, norm_id} = do_beta_eta_norm(arena, term_id, tag, left, right)
          {%{arena | norm_memo: norm_memo_put(arena.norm_memo, term_id, norm_id)}, norm_id}
        else
          {arena, term_id}
        end
    end
  end

  defp norm_memo_put(nm, term_id, term_id), do: memo_put(nm, term_id, term_id)

  defp norm_memo_put(nm, term_id, norm_id) when map_size(nm) >= @max_memo_entries,
    do: %{term_id => norm_id, norm_id => norm_id}

  defp norm_memo_put(nm, term_id, norm_id) do
    nm = Map.put(nm, term_id, norm_id)
    if is_map_key(nm, norm_id), do: nm, else: Map.put(nm, norm_id, norm_id)
  end

  defp do_beta_eta_norm(arena, term_id, tag, left, right) do
    case tag do
      @tag_app ->
        {arena, f_norm} = beta_eta_norm(arena, left)
        {arena, a_norm} = beta_eta_norm(arena, right)

        case Map.fetch!(arena.nodes, f_norm) do
          {@tag_lam, _, _, _dom, body_id} ->
            {arena, subbed} = subst_bvar(arena, body_id, 0, a_norm)
            beta_eta_norm(arena, subbed)

          _ ->
            if f_norm == left and a_norm == right do
              {arena, term_id}
            else
              mk_app(arena, f_norm, a_norm)
            end
        end

      @tag_lam ->
        {arena, b_norm} = beta_eta_norm(arena, right)

        # Eta-contraction: (^ [X]: (F @ X)) -> F when BVar(0) does not occur free in F
        case Map.fetch!(arena.nodes, b_norm) do
          {@tag_app, _, _, fun_id, arg_id} ->
            case Map.fetch!(arena.nodes, arg_id) do
              {@tag_bvar, _, _, 0, _} ->
                if not do_occurs_bvar?(arena.nodes, fun_id, 0) do
                  shift(arena, fun_id, -1, 1)
                else
                  if b_norm == right, do: {arena, term_id}, else: mk_lam(arena, left, b_norm)
                end

              _ ->
                if b_norm == right, do: {arena, term_id}, else: mk_lam(arena, left, b_norm)
            end

          _ ->
            if b_norm == right, do: {arena, term_id}, else: mk_lam(arena, left, b_norm)
        end

      @tag_forall ->
        {arena, b_norm} = beta_eta_norm(arena, right)
        if b_norm == right, do: {arena, term_id}, else: mk_forall(arena, left, b_norm)

      @tag_eq ->
        {arena, l_norm} = beta_eta_norm(arena, left)
        {arena, r_norm} = beta_eta_norm(arena, right)

        if l_norm == left and r_norm == right do
          {arena, term_id}
        else
          mk_eq(arena, l_norm, r_norm)
        end

      @tag_or ->
        {arena, l_norm} = beta_eta_norm(arena, left)
        {arena, r_norm} = beta_eta_norm(arena, right)

        case truth_value(arena, l_norm) do
          :true ->
            mk_const(arena, "$true", :o)

          :false ->
            case truth_value(arena, r_norm) do
              :true -> mk_const(arena, "$true", :o)
              _ -> {arena, r_norm}
            end

          nil ->
            case truth_value(arena, r_norm) do
              :true ->
                mk_const(arena, "$true", :o)

              :false ->
                {arena, l_norm}

              nil ->
                if l_norm == left and r_norm == right do
                  {arena, term_id}
                else
                  mk_or(arena, l_norm, r_norm)
                end
            end
        end

      @tag_not ->
        {arena, l_norm} = beta_eta_norm(arena, left)

        case Map.fetch!(arena.nodes, l_norm) do
          {@tag_not, _, _, inner_id, _} ->
            {arena, inner_id}

          {@tag_const, _, _, sym, _} ->
            case Map.get(arena.symbol_names, sym) do
              "$true" -> mk_const(arena, "$false", :o)
              "$false" -> mk_const(arena, "$true", :o)
              _ -> if l_norm == left, do: {arena, term_id}, else: mk_not(arena, l_norm)
            end

          _ ->
            if l_norm == left, do: {arena, term_id}, else: mk_not(arena, l_norm)
        end

      _ ->
        {arena, term_id}
    end
  end

  defp truth_value(%__MODULE__{nodes: nodes, symbol_names: names}, term_id) do
    case Map.fetch!(nodes, term_id) do
      {@tag_const, _, _, sym, _} ->
        case Map.get(names, sym) do
          "$true" -> :true
          "$false" -> :false
          _ -> nil
        end

      _ ->
        nil
    end
  end

  @doc """
  Returns the cached result for `key`, or computes it with `compute.(arena)` and
  caches it. Hash-consed terms never change, so a result that depends only on term
  ids (as for `shift/4`, `subst_bvar/4` and `beta_eta_norm/2`) holds for the arena's
  lifetime. Caching makes such walks linear in the size of the term DAG: walked as
  trees, shared definitions blow up exponentially (clausifying NUM642^4 took 131 s).
  Keys are tuples whose first element names the operation.
  """
  @spec memoize(t(), tuple(), (t() -> {t(), term()})) :: {t(), term()}
  def memoize(%__MODULE__{memo: memo} = arena, key, compute) do
    case memo do
      %{^key => result} ->
        {arena, result}

      _ ->
        {arena, result} = compute.(arena)
        {%{arena | memo: memo_put(arena.memo, key, result)}, result}
    end
  end

  # The cache is dropped when full: search keeps adding entries, and every strategy
  # carries its own arena. A miss only costs recomputation.
  defp memo_put(memo, key, result) when map_size(memo) >= @max_memo_entries,
    do: %{key => result}

  defp memo_put(memo, key, result), do: Map.put(memo, key, result)

  @doc "Checks if term_id is a boolean constant matching name (e.g. \"$true\" or \"$false\")."
  @spec truth_const?(t(), term_id(), String.t()) :: boolean()
  def truth_const?(%__MODULE__{native: nil, nodes: nodes, symbol_names: names}, term_id, name) do
    case Map.fetch!(nodes, term_id) do
      {@tag_const, _, _, sym, _} -> Map.get(names, sym) == name
      _ -> false
    end
  end

  def truth_const?(%__MODULE__{native: ref} = arena, term_id, name) do
    case Native.nif_arena_get_node(ref, term_id) do
      {@tag_const, _, _, sym, _} -> symbol_name(arena, sym) == name
      _ -> false
    end
  end

  @spec occurs_bvar?(t(), term_id(), non_neg_integer()) :: boolean()
  def occurs_bvar?(%__MODULE__{native: nil, nodes: nodes}, term_id, target_idx) do
    do_occurs_bvar?(nodes, term_id, target_idx)
  end

  def occurs_bvar?(%__MODULE__{native: ref}, term_id, target_idx) do
    Native.nif_arena_occurs_bvar(ref, term_id, target_idx)
  end

  defp do_occurs_bvar?(nodes, term_id, target_idx) do
    {tag, flags, _ty, left, right} = Map.fetch!(nodes, term_id)
    ld = bsr(flags, 3)

    cond do
      ld < @loose_depth_cap and ld <= target_idx ->
        false

      ld < @loose_depth_cap and ld == target_idx + 1 ->
        true

      band(flags, @flag_has_bvar) == 0 ->
        false

      true ->
        case tag do
          @tag_bvar ->
            left == target_idx

          @tag_app ->
            do_occurs_bvar?(nodes, left, target_idx) or do_occurs_bvar?(nodes, right, target_idx)

          @tag_lam ->
            do_occurs_bvar?(nodes, right, target_idx + 1)

          @tag_forall ->
            do_occurs_bvar?(nodes, right, target_idx + 1)

          @tag_eq ->
            do_occurs_bvar?(nodes, left, target_idx) or do_occurs_bvar?(nodes, right, target_idx)

          @tag_or ->
            do_occurs_bvar?(nodes, left, target_idx) or do_occurs_bvar?(nodes, right, target_idx)

          @tag_not ->
            do_occurs_bvar?(nodes, left, target_idx)

          _ ->
            false
        end
    end
  end

  # ---------------------------------------------------------------------------
  # Free-Variable Substitution, Occurs-Check, and Unification
  # ---------------------------------------------------------------------------

  @doc """
  Returns the set of free variables `{fvar_id, ty_id}` occurring in `term_id`.
  """
  @spec free_vars(t(), term_id()) :: MapSet.t({non_neg_integer(), type_id()})
  def free_vars(%__MODULE__{native: nil, nodes: nodes}, term_id) do
    collect_fvars(nodes, term_id, MapSet.new())
  end

  def free_vars(%__MODULE__{native: ref}, term_id) do
    ref |> Native.nif_arena_free_vars(term_id) |> MapSet.new()
  end

  defp collect_fvars(nodes, term_id, acc) do
    {tag, flags, ty_id, left, right} = Map.fetch!(nodes, term_id)

    if band(flags, @flag_has_fvar) == 0 do
      acc
    else
      case tag do
        @tag_fvar ->
          MapSet.put(acc, {left, ty_id})

        @tag_not ->
          collect_fvars(nodes, left, acc)

        t when t in [@tag_lam, @tag_forall] ->
          collect_fvars(nodes, right, acc)

        t when t in [@tag_app, @tag_eq, @tag_or] ->
          acc = collect_fvars(nodes, left, acc)
          collect_fvars(nodes, right, acc)

        _ ->
          acc
      end
    end
  end

  @doc """
  Returns the list of free-variable IDs occurring in `term_id` in O(1) tree traversal
  using the cached KBO metadata.
  """
  @spec fvar_ids(t(), term_id()) :: [non_neg_integer()]
  def fvar_ids(%__MODULE__{native: ref}, term_id) when not is_nil(ref) do
    Native.nif_arena_fvar_ids(ref, term_id)
  end

  def fvar_ids(%__MODULE__{} = arena, term_id) do
    {_w, vars} = term_weight_and_vars(arena, term_id)
    Map.keys(vars)
  end

  @doc """
  Applies a free-variable substitution `subst` (`%{fvar_id => replacement_term_id}`)
  to `term_id` and beta-eta normalizes any newly created redexes.
  """
  @spec subst_fvar(t(), term_id(), subst()) :: {t(), term_id()}
  def subst_fvar(%__MODULE__{} = arena, term_id, subst) when map_size(subst) == 0,
    do: {arena, term_id}

  def subst_fvar(%__MODULE__{native: ref} = arena, term_id, subst) when not is_nil(ref) do
    {arena, Native.nif_arena_subst_fvar(ref, term_id, subst)}
  end

  def subst_fvar(%__MODULE__{nodes: nodes} = arena, term_id, subst) do
    {_tag, flags, _ty_id, _left, _right} = Map.fetch!(nodes, term_id)

    if band(flags, @flag_has_fvar) == 0 do
      {arena, term_id}
    else
      {_w, vars} = term_weight_and_vars(arena, term_id)

      if not maps_share_key?(vars, subst) do
        {arena, term_id}
      else
        idempotent = subst_idempotent?(arena, subst)
        {arena, raw, _memo} = do_subst_fvar(arena, term_id, subst, 0, idempotent, %{})

        if raw == term_id do
          {arena, term_id}
        else
          beta_eta_norm(arena, raw)
        end
      end
    end
  end

  defp maps_share_key?(m1, m2) when map_size(m1) == 0 or map_size(m2) == 0, do: false

  defp maps_share_key?(m1, m2) do
    if map_size(m1) <= map_size(m2) do
      any_key_in_map?(:maps.next(:maps.iterator(m1)), m2)
    else
      any_key_in_map?(:maps.next(:maps.iterator(m2)), m1)
    end
  end

  defp any_key_in_map?(:none, _other), do: false

  defp any_key_in_map?({k, _v, iter}, other) do
    if is_map_key(other, k), do: true, else: any_key_in_map?(:maps.next(iter), other)
  end

  defp subst_idempotent?(_arena, subst) when map_size(subst) <= 1, do: true

  defp subst_idempotent?(arena, subst) do
    subst_idempotent_iter?(arena, subst, :maps.next(:maps.iterator(subst)))
  end

  defp subst_idempotent_iter?(_arena, _subst, :none), do: true

  defp subst_idempotent_iter?(arena, subst, {_v, rep_id, iter}) do
    {_w, rep_vars} = term_weight_and_vars(arena, rep_id)

    if maps_share_key?(rep_vars, subst) do
      false
    else
      subst_idempotent_iter?(arena, subst, :maps.next(iter))
    end
  end

  defp do_subst_fvar(%__MODULE__{nodes: nodes} = arena, term_id, subst, depth, idempotent, memo) do
    {tag, flags, _ty_id, left, right} = Map.fetch!(nodes, term_id)

    if band(flags, @flag_has_fvar) == 0 do
      {arena, term_id, memo}
    else
      case tag do
        @tag_fvar ->
          case subst do
            %{^left => rep_id} ->
              {arena, shifted} = shift(arena, rep_id, depth, 0)

              if idempotent do
                {arena, shifted, memo}
              else
                {_s_tag, s_flags, _s_ty, _s_l, _s_r} = Map.fetch!(arena.nodes, shifted)

                if band(s_flags, @flag_has_fvar) == 0 do
                  {arena, shifted, memo}
                else
                  sub_subst = Map.delete(subst, left)

                  if map_size(sub_subst) == 0 do
                    {arena, shifted, memo}
                  else
                    sub_idem = subst_idempotent?(arena, sub_subst)

                    {arena, res, _sub_memo} =
                      do_subst_fvar(arena, shifted, sub_subst, depth, sub_idem, %{})

                    {arena, res, memo}
                  end
                end
              end

            _ ->
              {arena, term_id, memo}
          end

        _ ->
          key = {term_id, depth}

          case memo do
            %{^key => cached} ->
              {arena, cached, memo}

            _ ->
              {arena, res, memo} =
                do_subst_fvar_compound(
                  arena,
                  term_id,
                  tag,
                  left,
                  right,
                  subst,
                  depth,
                  idempotent,
                  memo
                )

              {arena, res, Map.put(memo, key, res)}
          end
      end
    end
  end

  defp do_subst_fvar_compound(arena, term_id, tag, left, right, subst, depth, idempotent, memo) do
    case tag do
      @tag_app ->
        {arena, l2, memo} = do_subst_fvar(arena, left, subst, depth, idempotent, memo)
        {arena, r2, memo} = do_subst_fvar(arena, right, subst, depth, idempotent, memo)

        if l2 == left and r2 == right do
          {arena, term_id, memo}
        else
          {arena, res} = mk_app(arena, l2, r2)
          {arena, res, memo}
        end

      @tag_lam ->
        {arena, b2, memo} = do_subst_fvar(arena, right, subst, depth + 1, idempotent, memo)

        if b2 == right do
          {arena, term_id, memo}
        else
          {arena, res} = mk_lam(arena, left, b2)
          {arena, res, memo}
        end

      @tag_forall ->
        {arena, b2, memo} = do_subst_fvar(arena, right, subst, depth + 1, idempotent, memo)

        if b2 == right do
          {arena, term_id, memo}
        else
          {arena, res} = mk_forall(arena, left, b2)
          {arena, res, memo}
        end

      @tag_eq ->
        {arena, l2, memo} = do_subst_fvar(arena, left, subst, depth, idempotent, memo)
        {arena, r2, memo} = do_subst_fvar(arena, right, subst, depth, idempotent, memo)

        if l2 == left and r2 == right do
          {arena, term_id, memo}
        else
          {arena, res} = mk_eq(arena, l2, r2)
          {arena, res, memo}
        end

      @tag_or ->
        {arena, l2, memo} = do_subst_fvar(arena, left, subst, depth, idempotent, memo)
        {arena, r2, memo} = do_subst_fvar(arena, right, subst, depth, idempotent, memo)

        if l2 == left and r2 == right do
          {arena, term_id, memo}
        else
          {arena, res} = mk_or(arena, l2, r2)
          {arena, res, memo}
        end

      @tag_not ->
        {arena, l2, memo} = do_subst_fvar(arena, left, subst, depth, idempotent, memo)

        if l2 == left do
          {arena, term_id, memo}
        else
          {arena, res} = mk_not(arena, l2)
          {arena, res, memo}
        end

      _ ->
        {arena, term_id, memo}
    end
  end

  @spec occurs_fvar?(t(), term_id(), non_neg_integer(), subst()) :: boolean()
  def occurs_fvar?(arena, term_id, target_fvar, subst \\ %{})

  def occurs_fvar?(%__MODULE__{native: ref}, term_id, target_fvar, subst) when not is_nil(ref) do
    Native.nif_arena_occurs_fvar(ref, term_id, target_fvar, subst)
  end

  def occurs_fvar?(%__MODULE__{} = arena, term_id, target_fvar, subst)
      when map_size(subst) == 0 do
    {_w, vars} = term_weight_and_vars(arena, term_id)
    is_map_key(vars, target_fvar)
  end

  def occurs_fvar?(%__MODULE__{nodes: nodes}, term_id, target_fvar, subst) do
    do_occurs_fvar?(nodes, term_id, target_fvar, subst)
  end

  defp do_occurs_fvar?(nodes, term_id, target_fvar, subst) do
    {tag, flags, _ty_id, left, right} = Map.fetch!(nodes, term_id)

    if band(flags, @flag_has_fvar) == 0 do
      false
    else
      case tag do
        @tag_fvar ->
          if left == target_fvar do
            true
          else
            case subst do
              %{^left => rep} -> do_occurs_fvar?(nodes, rep, target_fvar, subst)
              _ -> false
            end
          end

        @tag_not ->
          do_occurs_fvar?(nodes, left, target_fvar, subst)

        t when t in [@tag_lam, @tag_forall] ->
          do_occurs_fvar?(nodes, right, target_fvar, subst)

        t when t in [@tag_app, @tag_eq, @tag_or] ->
          do_occurs_fvar?(nodes, left, target_fvar, subst) or
            do_occurs_fvar?(nodes, right, target_fvar, subst)

        _ ->
          false
      end
    end
  end

  @doc """
  One-way syntactic/symmetric-equality pattern matching (`pat_id` against `target_id`),
  binding only free variables in `pat_id` without modifying `target_id`.
  """
  @spec match_pattern(t(), term_id(), term_id(), subst()) :: {:ok, subst()} | :error
  def match_pattern(arena, pat_id, target_id, subst \\ %{})

  def match_pattern(%__MODULE__{native: ref}, pat_id, target_id, subst) when not is_nil(ref) do
    Native.nif_arena_match_pattern(ref, pat_id, target_id, subst)
  end

  def match_pattern(%__MODULE__{nodes: nodes}, pat_id, target_id, subst) do
    do_match_pattern(nodes, pat_id, target_id, subst, @match_eq_flip_depth)
  end

  defp do_match_pattern(nodes, pat_id, target_id, subst, eq_depth) do
    {tp, fp, ty_p, lp, rp} = Map.fetch!(nodes, pat_id)

    if band(fp, @flag_has_fvar) == 0 do
      if pat_id == target_id, do: {:ok, subst}, else: :error
    else
      {tt, ft, ty_t, lt, rt} = Map.fetch!(nodes, target_id)

      cond do
        ty_p != ty_t ->
          :error

        tp == @tag_fvar ->
          if has_loose_bvar_from_flags?(nodes, target_id, ft, 0) do
            :error
          else
            case subst do
              %{^lp => ^target_id} -> {:ok, subst}
              %{^lp => _} -> :error
              _ -> {:ok, Map.put(subst, lp, target_id)}
            end
          end

        tp == tt ->
          case tp do
            @tag_not ->
              do_match_pattern(nodes, lp, lt, subst, eq_depth)

            t when t in [@tag_lam, @tag_forall] ->
              if lp == lt, do: do_match_pattern(nodes, rp, rt, subst, eq_depth), else: :error

            @tag_eq ->
              with {:ok, s1} <- do_match_pattern(nodes, lp, lt, subst, eq_depth),
                   {:ok, s2} <- do_match_pattern(nodes, rp, rt, s1, eq_depth) do
                {:ok, s2}
              else
                :error ->
                  if lp == rp or lt == rt or eq_depth <= 0 do
                    :error
                  else
                    next_depth = eq_depth - 1

                    with {:ok, s1} <- do_match_pattern(nodes, lp, rt, subst, next_depth),
                         {:ok, s2} <- do_match_pattern(nodes, rp, lt, s1, next_depth) do
                      {:ok, s2}
                    end
                  end
              end

            t when t in [@tag_app, @tag_or] ->
              with {:ok, s1} <- do_match_pattern(nodes, lp, lt, subst, eq_depth) do
                do_match_pattern(nodes, rp, rt, s1, eq_depth)
              end

            _ ->
              :error
          end

        true ->
          :error
      end
    end
  end

  @doc """
  Unifies two HOL terms `s_id` and `t_id` under existing substitution `subst`.
  Supports syntactic first-order unification, alpha/beta/eta equivalence,
  higher-order pattern abstraction (`F @ c` / `F @ X`), and symmetric equality (`=`).
  Returns `{:ok, arena, subst}` or `:error`.
  """
  @spec unify(t(), term_id(), term_id(), subst()) :: {:ok, t(), subst()} | :error
  def unify(%__MODULE__{} = arena, s_id, t_id, subst \\ %{}) do
    {arena, s_norm} = subst_fvar(arena, s_id, subst)
    {arena, t_norm} = subst_fvar(arena, t_id, subst)

    if s_norm == t_norm do
      {:ok, arena, subst}
    else
      {ts, _fs, ty_s, ls, rs} = get_node(arena, s_norm)
      {tt, _ft, ty_t, lt, rt} = get_node(arena, t_norm)

      cond do
        ty_s != ty_t ->
          :error

        ts == @tag_fvar ->
          bind_fvar(arena, ls, t_norm, subst)

        tt == @tag_fvar ->
          bind_fvar(arena, lt, s_norm, subst)

        ts == @tag_lam and tt == @tag_lam and ls == lt ->
          unify(arena, rs, rt, subst)

        ts == @tag_not and tt == @tag_not ->
          unify(arena, ls, lt, subst)

        ts == @tag_eq and tt == @tag_eq ->
          case unify_pair(arena, ls, lt, rs, rt, subst) do
            {:ok, _, _} = ok -> ok
            :error -> unify_pair(arena, ls, rt, rs, lt, subst)
          end

        ts == @tag_or and tt == @tag_or ->
          unify_pair(arena, ls, lt, rs, rt, subst)

        ts == @tag_app and tt == @tag_app ->
          case unify_pair(arena, ls, lt, rs, rt, subst) do
            {:ok, _, _} = ok ->
              ok

            :error ->
              try_ho_pattern_unify(arena, s_norm, t_norm, subst)
          end

        ts == @tag_app or tt == @tag_app ->
          try_ho_pattern_unify(arena, s_norm, t_norm, subst)

        true ->
          :error
      end
    end
  end

  defp unify_pair(arena, l1, l2, r1, r2, subst) do
    with {:ok, arena, subst} <- unify(arena, l1, l2, subst) do
      unify(arena, r1, r2, subst)
    end
  end

  @doc """
  Returns true iff `term_id` contains an escaping (unbound) de Bruijn index `BVar(i)`
  with `i >= depth`. Closed lambda/forall terms return `false` at `depth = 0`.
  """
  @spec has_loose_bvar?(t(), term_id(), non_neg_integer()) :: boolean()
  def has_loose_bvar?(arena, term_id, depth \\ 0)

  def has_loose_bvar?(%__MODULE__{native: ref}, term_id, depth) when not is_nil(ref) do
    Native.nif_arena_has_loose_bvar(ref, term_id, depth)
  end

  def has_loose_bvar?(%__MODULE__{nodes: nodes}, term_id, depth) do
    {_tag, flags, _ty, _left, _right} = Map.fetch!(nodes, term_id)
    has_loose_bvar_from_flags?(nodes, term_id, flags, depth)
  end

  @compile {:inline, has_loose_bvar_from_flags?: 4}
  defp has_loose_bvar_from_flags?(nodes, term_id, flags, depth) do
    ld = bsr(flags, 3)

    cond do
      ld == 0 -> false
      ld < @loose_depth_cap -> ld > depth
      true -> do_has_loose_bvar?(nodes, term_id, depth)
    end
  end

  defp do_has_loose_bvar?(nodes, term_id, depth) do
    {tag, flags, _ty, left, right} = Map.fetch!(nodes, term_id)

    if band(flags, @flag_has_bvar) == 0 do
      false
    else
      case tag do
        @tag_bvar ->
          left >= depth

        @tag_not ->
          do_has_loose_bvar?(nodes, left, depth)

        t when t in [@tag_lam, @tag_forall] ->
          do_has_loose_bvar?(nodes, right, depth + 1)

        t when t in [@tag_app, @tag_eq, @tag_or] ->
          check_loose_bvar_binary(nodes, left, right, depth, %{}) == :loose

        _ ->
          false
      end
    end
  end

  # Memoized DAG traversal for `has_loose_bvar?/3`. `memo` maps each visited
  # non-leaf term_id to its exact maximum escaping de Bruijn index (`-1` if
  # closed), which is independent of `depth`. Short-circuits with `:loose` as
  # soon as any subterm has max escaping index >= `depth`.
  defp check_loose_bvar_binary(nodes, left, right, depth, memo) do
    case check_loose_bvar(nodes, left, depth, memo) do
      :loose ->
        :loose

      {l_max, memo} ->
        if left == right do
          {l_max, memo}
        else
          case check_loose_bvar(nodes, right, depth, memo) do
            :loose -> :loose
            {r_max, memo} -> {if(l_max >= r_max, do: l_max, else: r_max), memo}
          end
        end
    end
  end

  defp check_loose_bvar(nodes, term_id, depth, memo) do
    case memo do
      %{^term_id => m} ->
        if m >= depth, do: :loose, else: {m, memo}

      _ ->
        {tag, flags, _ty, left, right} = Map.fetch!(nodes, term_id)

        if band(flags, @flag_has_bvar) == 0 do
          {-1, memo}
        else
          case tag do
            @tag_bvar ->
              if left >= depth, do: :loose, else: {left, memo}

            @tag_not ->
              case check_loose_bvar(nodes, left, depth, memo) do
                :loose -> :loose
                {m, memo} -> {m, Map.put(memo, term_id, m)}
              end

            t when t in [@tag_lam, @tag_forall] ->
              case check_loose_bvar(nodes, right, depth + 1, memo) do
                :loose ->
                  :loose

                {r_max, memo} ->
                  m = if r_max > 0, do: r_max - 1, else: -1
                  {m, Map.put(memo, term_id, m)}
              end

            t when t in [@tag_app, @tag_eq, @tag_or] ->
              case check_loose_bvar_binary(nodes, left, right, depth, memo) do
                :loose -> :loose
                {m, memo} -> {m, Map.put(memo, term_id, m)}
              end

            _ ->
              {-1, memo}
          end
        end
    end
  end

  defp bind_fvar(arena, fvar_id, target_id, subst) do
    # Do not bind a free variable to a term with escaping de Bruijn bound variables
    if has_loose_bvar?(arena, target_id, 0) or occurs_fvar?(arena, target_id, fvar_id, subst) do
      :error
    else
      {:ok, arena, Map.put(subst, fvar_id, target_id)}
    end
  end

  # Pragmatic higher-order imitation/abstraction when head is a free function variable:
  # e.g. `Q @ u =?= rhs` where `Q` is an unbound FVar and `u` occurs in `rhs` -> `Q := ^ [X]: rhs[u := X]`
  defp try_ho_pattern_unify(arena, s_id, t_id, subst) do
    case match_fvar_app(arena, s_id, t_id, subst) do
      {:ok, _, _} = ok -> ok
      :error -> match_fvar_app(arena, t_id, s_id, subst)
    end
  end

  defp match_fvar_app(arena, app_id, other_id, subst) do
    case get_node(arena, app_id) do
      {@tag_app, _, _, fun_id, arg_id} ->
        case get_node(arena, fun_id) do
          {@tag_fvar, _, _f_ty, fvar_id, _} ->
            if occurs_fvar?(arena, other_id, fvar_id, subst) or
                 occurs_fvar?(arena, arg_id, fvar_id, subst) do
              :error
            else
              arg_ty = type_of(arena, arg_id)
              {arena, abstracted_body} = abstract_subterm(arena, other_id, arg_id, 0)

              if occurs_bvar?(arena, abstracted_body, 0) do
                {arena, lam_id} = mk_lam(arena, arg_ty, abstracted_body)
                bind_fvar(arena, fvar_id, lam_id, subst)
              else
                :error
              end
            end

          _ ->
            :error
        end

      _ ->
        :error
    end
  end

  @doc """
  Replaces occurrences of `target_id` inside `term_id` with `BVar(depth)`,
  shifting existing bound variables `>= depth` up by 1.
  """
  @spec abstract_subterm(t(), term_id(), term_id(), non_neg_integer()) :: {t(), term_id()}
  def abstract_subterm(%__MODULE__{} = arena, term_id, target_id, depth \\ 0) do
    if term_id == target_id do
      mk_bvar(arena, depth, type_of(arena, target_id))
    else
      {tag, _flags, ty_id, left, right} = get_node(arena, term_id)

      case tag do
        @tag_bvar ->
          if left >= depth, do: mk_bvar(arena, left + 1, ty_id), else: {arena, term_id}

        @tag_app ->
          {arena, l2} = abstract_subterm(arena, left, target_id, depth)
          {arena, r2} = abstract_subterm(arena, right, target_id, depth)
          mk_app(arena, l2, r2)

        @tag_lam ->
          {arena, t_shifted} = shift(arena, target_id, 1, 0)
          {arena, b2} = abstract_subterm(arena, right, t_shifted, depth + 1)
          mk_lam(arena, left, b2)

        @tag_forall ->
          {arena, t_shifted} = shift(arena, target_id, 1, 0)
          {arena, b2} = abstract_subterm(arena, right, t_shifted, depth + 1)
          mk_forall(arena, left, b2)

        @tag_eq ->
          {arena, l2} = abstract_subterm(arena, left, target_id, depth)
          {arena, r2} = abstract_subterm(arena, right, target_id, depth)
          mk_eq(arena, l2, r2)

        @tag_or ->
          {arena, l2} = abstract_subterm(arena, left, target_id, depth)
          {arena, r2} = abstract_subterm(arena, right, target_id, depth)
          mk_or(arena, l2, r2)

        @tag_not ->
          {arena, l2} = abstract_subterm(arena, left, target_id, depth)
          mk_not(arena, l2)

        _ ->
          {arena, term_id}
      end
    end
  end

  # ---------------------------------------------------------------------------
  # Typed Combinator Lowering (S, K, I, B, C) & Combinator Reduction
  # ---------------------------------------------------------------------------

  @doc """
  Lowers lambda-abstractions into binder-free typed Schönfinkel-Curry combinators
  (`S, K, I, B, C`) via Turner-style bracket abstraction, eliminating bound variables.
  """
  @spec to_combinators(t(), term_id()) :: {t(), term_id()}
  def to_combinators(%__MODULE__{} = arena, term_id) do
    {tag, _flags, _ty_id, left, right} = get_node(arena, term_id)

    case tag do
      @tag_app ->
        {arena, l_c} = to_combinators(arena, left)
        {arena, r_c} = to_combinators(arena, right)
        mk_app(arena, l_c, r_c)

      @tag_lam ->
        {arena, body_c} = to_combinators(arena, right)
        bracket_abstract(arena, left, body_c)

      @tag_eq ->
        {arena, l_c} = to_combinators(arena, left)
        {arena, r_c} = to_combinators(arena, right)
        mk_eq(arena, l_c, r_c)

      @tag_or ->
        {arena, l_c} = to_combinators(arena, left)
        {arena, r_c} = to_combinators(arena, right)
        mk_or(arena, l_c, r_c)

      @tag_not ->
        {arena, l_c} = to_combinators(arena, left)
        mk_not(arena, l_c)

      _ ->
        {arena, term_id}
    end
  end

  defp bracket_abstract(%__MODULE__{} = arena, var_ty, body_id) do
    {tag, _flags, body_ty, left, right} = get_node(arena, body_id)

    cond do
      tag == @tag_bvar and left == 0 ->
        {arena, i_ty} = intern_type(arena, {:arrow, var_ty, var_ty})
        mk_comb(arena, :i, i_ty)

      not occurs_bvar?(arena, body_id, 0) ->
        {arena, shifted} = shift(arena, body_id, -1, 1)
        {arena, ret_ty} = intern_type(arena, {:arrow, var_ty, body_ty})
        {arena, k_ty} = intern_type(arena, {:arrow, body_ty, ret_ty})
        {arena, k_node} = mk_comb(arena, :k, k_ty)
        mk_app(arena, k_node, shifted)

      tag == @tag_app ->
        f_has = occurs_bvar?(arena, left, 0)
        g_has = occurs_bvar?(arena, right, 0)

        cond do
          not f_has and elem(get_node(arena, right), 0) == @tag_bvar and
              elem(get_node(arena, right), 3) == 0 ->
            shift(arena, left, -1, 1)

          not f_has and g_has ->
            {arena, f_s} = shift(arena, left, -1, 1)
            {arena, g_abs} = bracket_abstract(arena, var_ty, right)
            f_ty = type_of(arena, f_s)
            g_abs_ty = type_of(arena, g_abs)
            {arena, res_ty} = intern_type(arena, {:arrow, var_ty, body_ty})
            {arena, b1} = intern_type(arena, {:arrow, g_abs_ty, res_ty})
            {arena, b_ty} = intern_type(arena, {:arrow, f_ty, b1})
            {arena, b_node} = mk_comb(arena, :b, b_ty)
            {arena, bf} = mk_app(arena, b_node, f_s)
            mk_app(arena, bf, g_abs)

          f_has and not g_has ->
            {arena, f_abs} = bracket_abstract(arena, var_ty, left)
            {arena, g_s} = shift(arena, right, -1, 1)
            f_abs_ty = type_of(arena, f_abs)
            g_ty = type_of(arena, g_s)
            {arena, res_ty} = intern_type(arena, {:arrow, var_ty, body_ty})
            {arena, c1} = intern_type(arena, {:arrow, g_ty, res_ty})
            {arena, c_ty} = intern_type(arena, {:arrow, f_abs_ty, c1})
            {arena, c_node} = mk_comb(arena, :c, c_ty)
            {arena, cf} = mk_app(arena, c_node, f_abs)
            mk_app(arena, cf, g_s)

          true ->
            {arena, f_abs} = bracket_abstract(arena, var_ty, left)
            {arena, g_abs} = bracket_abstract(arena, var_ty, right)
            f_abs_ty = type_of(arena, f_abs)
            g_abs_ty = type_of(arena, g_abs)
            {arena, res_ty} = intern_type(arena, {:arrow, var_ty, body_ty})
            {arena, s1} = intern_type(arena, {:arrow, g_abs_ty, res_ty})
            {arena, s_ty} = intern_type(arena, {:arrow, f_abs_ty, s1})
            {arena, s_node} = mk_comb(arena, :s, s_ty)
            {arena, sf} = mk_app(arena, s_node, f_abs)
            mk_app(arena, sf, g_abs)
        end
    end
  end

  @doc """
  Reduces combinator redexes (`I x -> x`, `K x y -> x`, `B f g x -> f (g x)`,
  `C f g x -> f x g`, `S f g x -> f x (g x)`) to normal form.
  """
  @spec comb_norm(t(), term_id()) :: {t(), term_id()}
  def comb_norm(%__MODULE__{} = arena, term_id) do
    {tag, _flags, _ty_id, left, right} = get_node(arena, term_id)

    case tag do
      @tag_app ->
        {arena, f} = comb_norm(arena, left)
        {arena, x} = comb_norm(arena, right)
        reduce_comb_spine(arena, f, x)

      @tag_eq ->
        {arena, l} = comb_norm(arena, left)
        {arena, r} = comb_norm(arena, right)
        mk_eq(arena, l, r)

      @tag_or ->
        {arena, l} = comb_norm(arena, left)
        {arena, r} = comb_norm(arena, right)
        mk_or(arena, l, r)

      @tag_not ->
        {arena, l} = comb_norm(arena, left)
        mk_not(arena, l)

      _ ->
        {arena, term_id}
    end
  end

  defp reduce_comb_spine(%__MODULE__{} = arena, f_id, x_id) do
    case get_node(arena, f_id) do
      {@tag_comb, _, _, @comb_i, _} ->
        {arena, x_id}

      {@tag_app, _, _, k_id, a_id} ->
        case get_node(arena, k_id) do
          {@tag_comb, _, _, @comb_k, _} ->
            {arena, a_id}

          {@tag_app, _, _, comb_id, arg1_id} ->
            case get_node(arena, comb_id) do
              {@tag_comb, _, _, @comb_b, _} ->
                {arena, gx} = mk_app(arena, a_id, x_id)
                {arena, fgx} = mk_app(arena, arg1_id, gx)
                comb_norm(arena, fgx)

              {@tag_comb, _, _, @comb_c, _} ->
                {arena, fx} = mk_app(arena, arg1_id, x_id)
                {arena, fxg} = mk_app(arena, fx, a_id)
                comb_norm(arena, fxg)

              {@tag_comb, _, _, @comb_s, _} ->
                {arena, fx} = mk_app(arena, arg1_id, x_id)
                {arena, gx} = mk_app(arena, a_id, x_id)
                {arena, s_res} = mk_app(arena, fx, gx)
                comb_norm(arena, s_res)

              _ ->
                mk_app(arena, f_id, x_id)
            end

          _ ->
            mk_app(arena, f_id, x_id)
        end

      _ ->
        mk_app(arena, f_id, x_id)
    end
  end

  # ---------------------------------------------------------------------------
  # Reference Knuth-Bendix Ordering (KBO) & SIMD Feature Vector (FVIndex)
  # ---------------------------------------------------------------------------

  @doc """
  Whether the tree size of `term_id` (the weight of `term_weight_and_vars/2`)
  exceeds `limit`. Stops after `limit` nodes, so it is cheap on huge shared terms.
  """
  @spec tree_size_exceeds?(t(), term_id(), non_neg_integer()) :: boolean()
  def tree_size_exceeds?(%__MODULE__{native: ref}, term_id, limit) when not is_nil(ref),
    do: Native.nif_arena_tree_size_exceeds(ref, term_id, limit)

  def tree_size_exceeds?(%__MODULE__{nodes: nodes}, term_id, limit),
    do: count_nodes(nodes, [term_id], limit + 1) == 0

  # Counts down `budget` per node over a work list; 0 means the budget ran out.
  defp count_nodes(_nodes, _stack, 0), do: 0
  defp count_nodes(_nodes, [], budget), do: budget

  defp count_nodes(nodes, [id | rest], budget) do
    {tag, _flags, _ty_id, left, right} = Map.fetch!(nodes, id)

    stack =
      case tag do
        t when t in [@tag_app, @tag_eq, @tag_or] -> [left, right | rest]
        t when t in [@tag_lam, @tag_forall] -> [right | rest]
        @tag_not -> [left | rest]
        _ -> rest
      end

    count_nodes(nodes, stack, budget - 1)
  end

  @doc """
  Computes the structural weight and free-variable multiset of `term_id` for KBO.
  """
  @spec term_weight_and_vars(t(), term_id()) ::
          {pos_integer(), %{non_neg_integer() => pos_integer()}}
  def term_weight_and_vars(%__MODULE__{native: ref}, term_id) when not is_nil(ref) do
    Native.nif_arena_term_weight_and_vars(ref, term_id)
  end

  def term_weight_and_vars(%__MODULE__{kbo_meta: meta} = arena, term_id) do
    case meta do
      %{^term_id => wv} -> wv
      _ -> walk_weight_and_vars(arena, term_id)
    end
  end

  @doc """
  Configures conjecture-relative symbol weights on a native arena: constants whose
  symbol id is in `conj_syms` have weight 1, all other constants have weight
  `non_conj_weight` (default 4). No-op on a pure-Elixir arena.
  """
  @spec set_conj_syms(t(), [non_neg_integer()], pos_integer()) :: :ok
  def set_conj_syms(arena, syms, non_conj_weight \\ 4)

  def set_conj_syms(%__MODULE__{native: ref}, syms, non_conj_weight) when not is_nil(ref) do
    Native.nif_arena_set_conj_syms(ref, syms, non_conj_weight)
  end

  def set_conj_syms(%__MODULE__{}, _syms, _non_conj_weight), do: :ok

  @doc """
  Sum of conjecture-relative term weights over `atom_ids`. Uses the O(1)-memoized
  native path when available, falling back to an Elixir walk otherwise.
  """
  @spec clause_conj_weight(t(), [term_id()], MapSet.t(), pos_integer()) :: non_neg_integer()
  def clause_conj_weight(%__MODULE__{native: ref}, atom_ids, _conj_syms, _non_conj_w)
      when not is_nil(ref) do
    Native.nif_arena_clause_conj_weight(ref, atom_ids)
  end

  def clause_conj_weight(%__MODULE__{} = arena, atom_ids, conj_syms, non_conj_w) do
    Enum.reduce(atom_ids, 0, fn aid, acc ->
      acc + elixir_conj_weight(arena, aid, conj_syms, non_conj_w)
    end)
  end

  defp elixir_conj_weight(arena, term_id, conj_syms, non_conj_w) do
    {tag, _flags, _ty, left, right} = get_node(arena, term_id)

    case tag do
      @tag_const ->
        if MapSet.member?(conj_syms, left), do: 1, else: non_conj_w

      t when t in [@tag_fvar, @tag_bvar, @tag_comb, @tag_skolem] ->
        1

      @tag_not ->
        1 + elixir_conj_weight(arena, left, conj_syms, non_conj_w)

      t when t in [@tag_lam, @tag_forall] ->
        1 + elixir_conj_weight(arena, right, conj_syms, non_conj_w)

      t when t in [@tag_app, @tag_eq, @tag_or] ->
        1 + elixir_conj_weight(arena, left, conj_syms, non_conj_w) +
          elixir_conj_weight(arena, right, conj_syms, non_conj_w)

      _ ->
        1
    end
  end

  # Computed once per node when it is interned; children are interned first.
  defp node_kbo_meta(arena, meta, {tag, flags, _ty_id, left, right}) do
    case tag do
      @tag_fvar ->
        {1, %{left => 1}}

      t when t in [@tag_bvar, @tag_const, @tag_comb, @tag_skolem] ->
        {1, %{}}

      @tag_not ->
        {w, v} = fetch_kbo_meta(arena, meta, left)
        {1 + w, v}

      t when t in [@tag_lam, @tag_forall] ->
        {w, v} = fetch_kbo_meta(arena, meta, right)
        {1 + w, v}

      t when t in [@tag_app, @tag_eq, @tag_or] ->
        if band(flags, @flag_has_fvar) == 0 do
          {wl, _} = fetch_kbo_meta(arena, meta, left)
          {wr, _} = fetch_kbo_meta(arena, meta, right)
          {1 + wl + wr, %{}}
        else
          {wl, vl} = fetch_kbo_meta(arena, meta, left)
          {wr, vr} = fetch_kbo_meta(arena, meta, right)
          {1 + wl + wr, merge_vars(vl, vr)}
        end
    end
  end

  defp fetch_kbo_meta(arena, meta, id) do
    case meta do
      %{^id => wv} -> wv
      _ -> walk_weight_and_vars(arena, id)
    end
  end

  defp merge_vars(vl, vr) when map_size(vl) == 0, do: vr
  defp merge_vars(vl, vr) when map_size(vr) == 0, do: vl

  defp merge_vars(vl, vr) when map_size(vl) == 1 do
    {k, c, _} = :maps.next(:maps.iterator(vl))

    case vr do
      %{^k => c2} -> Map.put(vr, k, c + c2)
      _ -> Map.put(vr, k, c)
    end
  end

  defp merge_vars(vl, vr) when map_size(vr) == 1 do
    {k, c, _} = :maps.next(:maps.iterator(vr))

    case vl do
      %{^k => c2} -> Map.put(vl, k, c + c2)
      _ -> Map.put(vl, k, c)
    end
  end

  defp merge_vars(vl, vr) do
    if map_size(vl) <= map_size(vr) do
      merge_vars_iter(:maps.next(:maps.iterator(vl)), vr)
    else
      merge_vars_iter(:maps.next(:maps.iterator(vr)), vl)
    end
  end

  defp merge_vars_iter(:none, acc), do: acc

  defp merge_vars_iter({k, c, iter}, acc) do
    acc =
      case acc do
        %{^k => c2} -> Map.put(acc, k, c + c2)
        _ -> Map.put(acc, k, c)
      end

    merge_vars_iter(:maps.next(iter), acc)
  end

  # The reference walk, for arenas whose nodes lack `kbo_meta`.
  defp walk_weight_and_vars(arena, term_id) do
    {tag, _flags, _ty_id, left, right} = Map.fetch!(arena.nodes, term_id)

    case tag do
      @tag_fvar ->
        {1, %{left => 1}}

      @tag_bvar ->
        {1, %{}}

      t when t in [@tag_const, @tag_comb, @tag_skolem] ->
        {1, %{}}

      @tag_not ->
        {w, v} = term_weight_and_vars(arena, left)
        {1 + w, v}

      t when t in [@tag_lam, @tag_forall] ->
        {w, v} = term_weight_and_vars(arena, right)
        {1 + w, v}

      t when t in [@tag_app, @tag_eq, @tag_or] ->
        {wl, vl} = term_weight_and_vars(arena, left)
        {wr, vr} = term_weight_and_vars(arena, right)
        {1 + wl + wr, merge_vars(vl, vr)}
    end
  end

  @doc """
  Reference Knuth-Bendix Ordering comparison (`:gt | :lt | :eq | :inc`) between two
  terms `s_id` and `t_id`. Mirrors the native Rust KBO kernel for Gate 2 differential testing.
  """
  @spec kbo_compare(t(), term_id(), term_id()) :: :gt | :lt | :eq | :inc
  def kbo_compare(%__MODULE__{}, term_id, term_id), do: :eq

  def kbo_compare(%__MODULE__{native: ref}, s_id, t_id) when not is_nil(ref) do
    Native.nif_arena_kbo_compare(ref, s_id, t_id)
  end

  def kbo_compare(%__MODULE__{} = arena, s_id, t_id) do
    {ws, vs} = term_weight_and_vars(arena, s_id)
    {wt, vt} = term_weight_and_vars(arena, t_id)

    cond do
      ws > wt ->
        if vars_dominate?(vs, vt), do: :gt, else: :inc

      wt > ws ->
        if vars_dominate?(vt, vs), do: :lt, else: :inc

      vs == vt ->
        kbo_lex(arena, s_id, t_id)

      true ->
        :inc
    end
  end

  defp vars_dominate?(_v_big, v_small) when map_size(v_small) == 0, do: true

  defp vars_dominate?(v_big, v_small) when map_size(v_big) < map_size(v_small), do: false

  defp vars_dominate?(v_big, v_small) do
    vars_dominate_iter?(v_big, :maps.next(:maps.iterator(v_small)))
  end

  defp vars_dominate_iter?(_v_big, :none), do: true

  defp vars_dominate_iter?(v_big, {var, count, iter}) do
    case v_big do
      %{^var => big_count} when big_count >= count ->
        vars_dominate_iter?(v_big, :maps.next(iter))

      _ ->
        false
    end
  end

  defp kbo_lex(%__MODULE__{nodes: nodes} = arena, s_id, t_id) do
    {ts, _, _, ls, rs} = Map.fetch!(nodes, s_id)
    {tt, _, _, lt, rt} = Map.fetch!(nodes, t_id)

    cond do
      ts != tt ->
        if ts > tt, do: :gt, else: :lt

      ts in [@tag_const, @tag_comb, @tag_skolem, @tag_bvar] ->
        cond do
          ls > lt -> :gt
          ls < lt -> :lt
          true -> :eq
        end

      ts == @tag_not ->
        kbo_compare(arena, ls, lt)

      ts in [@tag_lam, @tag_forall] ->
        if ls != lt do
          if ls > lt, do: :gt, else: :lt
        else
          kbo_compare(arena, rs, rt)
        end

      ts in [@tag_app, @tag_eq, @tag_or] ->
        case kbo_compare(arena, ls, lt) do
          :eq -> kbo_compare(arena, rs, rt)
          other -> other
        end

      true ->
        :inc
    end
  end

  @zero_fv {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}

  @doc """
  Computes a 16-lane u32 feature vector (`FVIndex`) for SIMD forward/backward
  subsumption filtering (Schulz 2013).
  """
  @spec feature_vector(t(), term_id()) :: [non_neg_integer()]
  def feature_vector(%__MODULE__{native: ref}, term_id) when not is_nil(ref) do
    Native.nif_arena_feature_vector(ref, term_id)
  end

  def feature_vector(%__MODULE__{nodes: nodes}, term_id) do
    {depth, acc} = walk_fv(nodes, term_id, @zero_fv)
    Tuple.to_list(put_elem(acc, 1, depth))
  end

  @spec fv_subsumes?([non_neg_integer()], [non_neg_integer()]) :: boolean()
  def fv_subsumes?(fv_cand, fv_target) do
    Enum.zip_with(fv_cand, fv_target, fn a, b -> a <= b end)
    |> Enum.all?()
  end

  defp walk_fv(nodes, term_id, acc) do
    {tag, _flags, _ty_id, left, right} = Map.fetch!(nodes, term_id)
    acc = put_elem(acc, 0, elem(acc, 0) + 1)

    acc =
      if tag >= 1 and tag <= 11 do
        idx = tag + 1
        put_elem(acc, idx, elem(acc, idx) + 1)
      else
        acc
      end

    case tag do
      @tag_const ->
        bucket = 13 + rem(left, 3)
        {1, put_elem(acc, bucket, elem(acc, bucket) + 1)}

      t when t in [@tag_bvar, @tag_fvar, @tag_comb, @tag_skolem] ->
        {1, acc}

      @tag_not ->
        {d, acc} = walk_fv(nodes, left, acc)
        {1 + d, acc}

      t when t in [@tag_lam, @tag_forall] ->
        {d, acc} = walk_fv(nodes, right, acc)
        {1 + d, acc}

      t when t in [@tag_app, @tag_eq, @tag_or] ->
        {dl, acc} = walk_fv(nodes, left, acc)
        {dr, acc} = walk_fv(nodes, right, acc)
        {1 + max(dl, dr), acc}
    end
  end

  # ---------------------------------------------------------------------------
  # Content-Addressed Skolemization & Zero-Copy Binary Export
  # ---------------------------------------------------------------------------

  @doc """
  The 32-bit content-addressed Skolem hash of the term DAG rooted at `root_id`,
  taken from its canonical digest (`canonical_bytes/2`), so it does not depend on
  arena insertion order.
  """
  @spec skolem_hash(t(), term_id()) :: non_neg_integer()
  def skolem_hash(%__MODULE__{} = arena, root_id) do
    canonical = canonical_bytes(arena, root_id)
    <<hash32::32-big, _rest::binary>> = :crypto.hash(:sha256, canonical)
    hash32
  end

  @spec mk_skolem(t(), term_id(), term()) :: {t(), term_id()}
  def mk_skolem(%__MODULE__{} = arena, quantified_predicate_id, skolem_ty) do
    {arena, ty_id} = intern_type(arena, skolem_ty)
    sk_hash = skolem_hash(arena, quantified_predicate_id)
    intern_node(arena, @tag_skolem, @flag_has_skolem, ty_id, sk_hash, quantified_predicate_id)
  end

  @doc "Returns true iff `term_id` contains a Skolem symbol (O(1) flag test)."
  @spec has_skolem?(t(), term_id()) :: boolean()
  def has_skolem?(%__MODULE__{} = arena, term_id) do
    {_tag, flags, _ty, _l, _r} = get_node(arena, term_id)
    band(flags, @flag_has_skolem) != 0
  end

  @doc """
  A canonical structural digest of `term_id`, independent of arena insertion order:
  the SHA-256 of the node's tag and type with the digests of its children (a Merkle
  hash), so it is linear in the size of the term DAG. A plain serialization would
  be as large as the term as a tree, which is exponential for shared definitions.
  """
  @spec canonical_bytes(t(), term_id()) :: binary()
  def canonical_bytes(%__MODULE__{} = arena, term_id) do
    {digest, _memo} = canonical_digest(arena, term_id, %{})
    digest
  end

  defp canonical_digest(arena, term_id, memo) do
    case memo do
      %{^term_id => digest} ->
        {digest, memo}

      _ ->
        {bytes, memo} = canonical_node_bytes(arena, term_id, memo)
        digest = :crypto.hash(:sha256, bytes)
        {digest, Map.put(memo, term_id, digest)}
    end
  end

  defp canonical_node_bytes(arena, term_id, memo) do
    {tag, _flags, ty_id, left, right} = get_node(arena, term_id)
    ty_bytes = canonical_type_bytes(arena, ty_id)

    case tag do
      @tag_const ->
        name = symbol_name(arena, left)
        {<<@tag_const::8, ty_bytes::binary, byte_size(name)::16-big, name::binary>>, memo}

      @tag_bvar ->
        {<<@tag_bvar::8, ty_bytes::binary, left::32-big>>, memo}

      @tag_fvar ->
        {<<@tag_fvar::8, ty_bytes::binary, left::32-big>>, memo}

      @tag_comb ->
        {<<@tag_comb::8, ty_bytes::binary, left::8>>, memo}

      @tag_skolem ->
        {<<@tag_skolem::8, ty_bytes::binary, left::32-big>>, memo}

      tag when tag in [@tag_app, @tag_eq, @tag_or] ->
        {l, memo} = canonical_digest(arena, left, memo)
        {r, memo} = canonical_digest(arena, right, memo)
        ty_part = if tag == @tag_app, do: ty_bytes, else: <<>>
        {<<tag::8, ty_part::binary, l::binary, r::binary>>, memo}

      tag when tag in [@tag_lam, @tag_forall] ->
        {b, memo} = canonical_digest(arena, right, memo)
        dom_bytes = canonical_type_bytes(arena, left)
        {<<tag::8, ty_bytes::binary, dom_bytes::binary, b::binary>>, memo}

      @tag_not ->
        {l, memo} = canonical_digest(arena, left, memo)
        {<<@tag_not::8, l::binary>>, memo}
    end
  end

  defp canonical_type_bytes(%__MODULE__{} = arena, ty_id) do
    case type_def(arena, ty_id) do
      :o ->
        <<0>>

      :i ->
        <<1>>

      {:base, name} ->
        <<2, byte_size(name)::16-big, name::binary>>

      {:arrow, d, c} ->
        <<3, canonical_type_bytes(arena, d)::binary, canonical_type_bytes(arena, c)::binary>>
    end
  end

  @doc """
  Exports the entire arena node table as a contiguous big-endian binary buffer
  (`12 * N` bytes) suitable for zero-copy Rustler NIF inspection.
  """
  @spec to_flat_binary(t()) :: binary()
  def to_flat_binary(%__MODULE__{native: ref}) when not is_nil(ref) do
    {nodes_bin, _types, _syms} = Native.nif_arena_to_elixir(ref)
    nodes_bin
  end

  def to_flat_binary(%__MODULE__{} = arena) do
    count = map_size(arena.nodes)

    if count == 0 do
      <<>>
    else
      0..(count - 1)
      |> Enum.map(fn id ->
        {tag, flags, type_id, left, right} = Map.fetch!(arena.nodes, id)
        encode_node(tag, flags, type_id, left, right)
      end)
      |> IO.iodata_to_binary()
    end
  end
end
