defmodule Astraea.Lemmas do
  @moduledoc """
  Proving with proposed lemmas (a cut on the problem level).

  A lemma is a closed formula over the problem's signature, proposed by any source
  (the intermediate steps of an external proof, a learned model, a user). It is
  never trusted: `prove/2` first proves every lemma from the problem's assumptions
  (the conjecture removed, earlier proved lemmas available), and only lemmas
  proved there join the assumptions of the final attempt on the conjecture. Each
  of these refutations passes `Astraea.ProofChecker.verify_refutation/2` inside
  `Astraea.Prover`, and the lemmas are proved in order, each only from the
  assumptions and earlier lemmas, so the cut is well founded:
  `Ax ⊢ L1, Ax + L1 ⊢ L2, ..., Ax + L1..Ln ⊢ C` gives `Ax ⊢ C`.

  Lemmas enter the problem as TPTP statements with role `lemma` (see
  `with_lemmas/3`), which `Astraea.TptpLower` keeps as assumptions; `prove/2` takes
  them out of the assumptions before anything is proved. Proved lemmas are passed
  to the final attempt with role `hypothesis`, so the SInE filter keeps them.
  """

  alias Astraea.{Prover, TptpLower}

  @lemma_role "lemma"

  @type lemma_result :: {String.t(), :proved | :failed | :skipped, non_neg_integer()}

  @doc """
  Lowers the problem at `path` with `lemmas` (THF formula strings) appended as
  statements `thf(astraea_lemma_<i>, lemma, ...)`. Options are those of
  `Astraea.TptpLower.from_string/2` (`:tptp_root`). Lemmas that do not parse or
  type-check make the whole lowering fail, so callers with untrusted lemmas use
  `lower_valid/3`.
  """
  @spec with_lemmas(Path.t(), [String.t()], keyword()) :: {:ok, TptpLower.t()} | {:error, term()}
  def with_lemmas(path, lemmas, opts \\ []) do
    statements =
      lemmas
      |> Enum.with_index(1)
      |> Enum.map_join("\n", fn {f, i} -> "thf(astraea_lemma_#{i}, #{@lemma_role}, #{f})." end)

    path
    |> File.read!()
    |> Kernel.<>("\n" <> statements <> "\n")
    |> TptpLower.from_string(opts)
  end

  @doc """
  Like `with_lemmas/3`, but drops lemmas that make lowering fail (checked one at a
  time against the plain problem). Returns the lowered problem with the accepted
  lemmas and the number of rejected ones.
  """
  @spec lower_valid(Path.t(), [String.t()], keyword()) ::
          {:ok, TptpLower.t(), non_neg_integer()} | {:error, term()}
  def lower_valid(path, lemmas, opts \\ []) do
    case with_lemmas(path, lemmas, opts) do
      {:ok, lowered} ->
        {:ok, lowered, 0}

      {:error, _} ->
        ok = Enum.filter(lemmas, &match?({:ok, _}, with_lemmas(path, [&1], opts)))

        case with_lemmas(path, ok, opts) do
          {:ok, lowered} -> {:ok, lowered, length(lemmas) - length(ok)}
          err -> err
        end
    end
  end

  @doc """
  Proves the conjecture of `lowered` with its `lemma` statements as cuts.

  Options: `:lemma_ms` (time per lemma, default 1000), `:lemma_budget_ms` (time
  for all lemmas together, default 40% of `:timeout_ms`), `:timeout_ms` (total,
  default 10000), and `:prove`, a function `(lowered, timeout_ms) -> result` used
  for the lemmas and the final attempt (default `Astraea.Prover.prove_lowered/2`
  with the remaining options). Returns `{result, lemma_results}` where `result`
  is the final attempt's `Astraea.Prover.result()`.
  """
  @spec prove(TptpLower.t(), keyword()) :: {Prover.result(), [lemma_result()]}
  def prove(%TptpLower{} = lowered, opts \\ []) do
    total = Keyword.get(opts, :timeout_ms, 10_000)
    per_lemma = Keyword.get(opts, :lemma_ms, 1_000)
    budget = Keyword.get(opts, :lemma_budget_ms, div(total * 2, 5))

    prove_fun =
      Keyword.get_lazy(opts, :prove, fn ->
        prover_opts = Keyword.drop(opts, [:lemma_ms, :lemma_budget_ms, :prove, :timeout_ms])
        &Prover.prove_lowered(&1, Keyword.put(prover_opts, :timeout_ms, &2))
      end)

    t0 = now()
    {lemmas, axioms} = Enum.split_with(lowered.axioms, fn {_, role, _} -> role == @lemma_role end)
    # Assumptions that depend on the conjecture cannot support a lemma.
    base = Enum.reject(axioms, fn {_, role, _} -> role == "negated_conjecture" end)

    {proved, results} =
      Enum.reduce(lemmas, {[], []}, fn {name, _role, id}, {proved, results} ->
        left = budget - (now() - t0)

        if left < 100 do
          {proved, [{name, :skipped, 0} | results]}
        else
          t1 = now()
          problem = %{lowered | axioms: base ++ Enum.reverse(proved), conjectures: [{name, id}]}

          case prove_fun.(problem, min(per_lemma, left)) do
            {:proved, _, _} ->
              {[{name, "hypothesis", id} | proved], [{name, :proved, now() - t1} | results]}

            _ ->
              {proved, [{name, :failed, now() - t1} | results]}
          end
        end
      end)

    left = max(total - (now() - t0), 100)
    result = prove_fun.(%{lowered | axioms: axioms ++ Enum.reverse(proved)}, left)
    {result, Enum.reverse(results)}
  end

  defp now, do: System.monotonic_time(:millisecond)
end
