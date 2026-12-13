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
