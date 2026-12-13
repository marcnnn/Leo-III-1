defmodule Astraea.Native do
  @moduledoc """
  Layer 4 Native Rustler NIF bindings (`astraea_native`) for zero-copy Arena KBO
  ordering, SIMD 16-lane Feature-Vector (`FVIndex`) subsumption, and SIMD 8-lane
  Fingerprint (`FingerprintIndex`) compatibility filtering.
  """

  use Rustler,
    otp_app: :astraea,
    crate: "astraea_native"

  @spec nif_kbo_compare(binary(), non_neg_integer(), non_neg_integer()) ::
          :gt | :lt | :eq | :inc
  def nif_kbo_compare(_arena_bin, _s_id, _t_id),
    do: :erlang.nif_error(:nif_not_loaded)

  @spec nif_feature_vector(binary(), non_neg_integer()) :: [non_neg_integer()]
  def nif_feature_vector(_arena_bin, _term_id),
    do: :erlang.nif_error(:nif_not_loaded)

  @spec nif_fv_subsumes_batch([non_neg_integer()], binary()) :: [non_neg_integer()]
  def nif_fv_subsumes_batch(_cand_fv, _targets_bin),
    do: :erlang.nif_error(:nif_not_loaded)

  @spec nif_fv_table_new() :: reference()
  def nif_fv_table_new(),
    do: :erlang.nif_error(:nif_not_loaded)

  @spec nif_fv_table_push(reference(), non_neg_integer(), non_neg_integer(), binary()) ::
          {reference(), non_neg_integer()}
  def nif_fv_table_push(_table_ref, _expected_len, _id, _fv_bin),
    do: :erlang.nif_error(:nif_not_loaded)

  @spec nif_fv_table_query_one(
          reference(),
          non_neg_integer(),
          :subsumers | :subsumed,
          binary()
        ) :: [non_neg_integer()]
  def nif_fv_table_query_one(_table_ref, _limit, _dir, _query_bin),
    do: :erlang.nif_error(:nif_not_loaded)

  @spec nif_fv_table_query(
          reference(),
          non_neg_integer(),
          :subsumers | :subsumed,
          binary()
        ) :: [[non_neg_integer()]]
  def nif_fv_table_query(_table_ref, _limit, _dir, _queries_bin),
    do: :erlang.nif_error(:nif_not_loaded)

  @spec nif_fv_table_compact(reference(), non_neg_integer(), [non_neg_integer()]) ::
          {reference(), non_neg_integer()}
  def nif_fv_table_compact(_table_ref, _limit, _live_ids),
    do: :erlang.nif_error(:nif_not_loaded)

  @spec nif_fp_table_new() :: reference()
  def nif_fp_table_new(),
    do: :erlang.nif_error(:nif_not_loaded)

  @spec nif_fp_table_push(reference(), non_neg_integer(), binary()) ::
          {reference(), non_neg_integer()}
  def nif_fp_table_push(_table_ref, _expected_len, _fp_bin),
    do: :erlang.nif_error(:nif_not_loaded)

  @spec nif_fp_table_query(
          reference(),
          non_neg_integer(),
          :unify | :match,
          binary()
        ) :: [[non_neg_integer()]]
  def nif_fp_table_query(_table_ref, _limit, _mode, _queries_bin),
    do: :erlang.nif_error(:nif_not_loaded)

  # ---------------------------------------------------------------------------
  # Worker-private NativeArena resource (`ResourceArc<Mutex<NativeArena>>`)
  # ---------------------------------------------------------------------------

  def nif_arena_from_elixir(_nodes_bin, _types, _symbols),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_to_elixir(_arena_ref),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_node_count(_arena_ref),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_sync_meta(_arena_ref, _known_types, _known_syms),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_get_node(_arena_ref, _id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_intern_type(_arena_ref, _ty_term),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_type_def(_arena_ref, _ty_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_intern_symbol(_arena_ref, _name),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_symbol_name(_arena_ref, _sym_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_intern_node(_arena_ref, _tag, _flags, _ty_id, _left, _right),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_lookup_const(_arena_ref, _name, _ty_term),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_mk_const(_arena_ref, _name, _ty_term),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_mk_bvar(_arena_ref, _idx, _ty_term),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_mk_fvar(_arena_ref, _var_id, _ty_term),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_mk_app(_arena_ref, _fun_id, _arg_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_mk_lam(_arena_ref, _var_ty_term, _body_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_mk_eq(_arena_ref, _lhs_id, _rhs_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_mk_not(_arena_ref, _arg_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_mk_or(_arena_ref, _lhs_id, _rhs_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_mk_forall(_arena_ref, _var_ty_term, _body_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_mk_comb(_arena_ref, _comb_id, _ty_term),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_shift(_arena_ref, _term_id, _delta, _cutoff),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_subst_bvar(_arena_ref, _body_id, _bvar_idx, _rep_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_beta_eta_norm(_arena_ref, _term_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_occurs_bvar(_arena_ref, _term_id, _target_idx),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_has_loose_bvar(_arena_ref, _term_id, _depth),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_free_vars(_arena_ref, _term_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_fvar_ids(_arena_ref, _term_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_occurs_fvar(_arena_ref, _term_id, _target_fvar, _subst),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_subst_fvar(_arena_ref, _term_id, _subst),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_subst_idempotent(_arena_ref, _subst),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_match_pattern(_arena_ref, _pat_id, _target_id, _subst),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_match_exact(_arena_ref, _pat_id, _target_id, _subst),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_term_weight_and_vars(_arena_ref, _term_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_kbo_compare(_arena_ref, _s_id, _t_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_tree_size_exceeds(_arena_ref, _term_id, _limit),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_feature_vector(_arena_ref, _term_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_clause_fv(_arena_ref, _lits),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_count_symbols(_arena_ref, _term_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_redex_positions(_arena_ref, _term_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_fingerprint(_arena_ref, _term_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_rename_loose(_arena_ref, _term_id, _renaming),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_fo_unify(_arena_ref, _pairs),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_unify(_arena_ref, _pairs, _next_fvar, _max_depth, _max_unifiers, _max_steps),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_unify_with_constraints(
        _arena_ref,
        _pairs,
        _next_fvar,
        _max_depth,
        _max_unifiers,
        _max_steps,
        _max_constraints,
        _max_constrained
      ),
      do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_subsumes(_arena_ref, _c_lits, _d_lits),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_replace_subterm(_arena_ref, _term_id, _from_id, _to_id),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_atom_subterms_and_flex(_arena_ref, _atom_id, _green?, _paramod_flex?, _with_fp?),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_canonical_clause_sig(_arena_ref, _lits),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_set_conj_syms(_arena_ref, _syms, _non_conj_weight),
    do: :erlang.nif_error(:nif_not_loaded)

  def nif_arena_clause_conj_weight(_arena_ref, _atom_ids),
    do: :erlang.nif_error(:nif_not_loaded)

  @doc """
  Packs a list of 16-lane feature vectors into a contiguous 64-byte-per-vector
  big-endian binary for `nif_fv_subsumes_batch/2`.
  """
  @spec pack_feature_vectors([[non_neg_integer()]]) :: binary()
  def pack_feature_vectors(fvs) do
    for fv <- fvs, lane <- fv, into: <<>> do
      <<lane::32-big>>
    end
  end
end
