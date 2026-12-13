defmodule Astraea.ClausifierLeoTest do
  use ExUnit.Case, async: true

  alias Astraea.{Arena, Clausifier, ProofChecker, Prover, RelevanceFilter, TptpLower}
  alias Astraea.External.{TffPrinter, ThfPrinter}

  defp lower(src) do
    {:ok, lowered} = TptpLower.from_string(src)
    lowered
  end

  defp def_names(arena, clauses) do
    for clause <- clauses,
        {_pol, atom} <- clause,
        name <- consts(arena, atom),
        String.starts_with?(name, "def_"),
        uniq: true,
        do: name
  end

  defp consts(arena, id) do
    case Arena.get_node(arena, id) do
      {1, _, _, sym, _} -> [Map.fetch!(arena.symbol_names, sym)]
      {7, _, _, l, _} -> consts(arena, l)
      {t, _, _, l, r} when t in [4, 6, 8] -> consts(arena, l) ++ consts(arena, r)
      {t, _, _, _, r} when t in [5, 9] -> consts(arena, r)
      _ -> []
    end
  end

  defp assert_kernel_refutation(arena, clauses, opts \\ []) do
    assert {:proved, steps, stats} =
             Prover.prove_clauses(arena, clauses, [timeout_ms: 3_000] ++ opts)

    assert :ok = ProofChecker.verify_refutation(stats.arena, steps)
  end

  defp refute_refutation(arena, clauses) do
    result = Prover.prove_clauses(arena, clauses, timeout_ms: 1_500)
    refute match?({:proved, _, _}, result)
  end

  # Without renaming, the axiom distributes to 3 * 3 * 3 = 27 clauses.
  @dnf """
  thf(p_decl, type, p: $i > $o). thf(q_decl, type, q: $i > $o).
  thf(r_decl, type, r: $i > $o). thf(s_decl, type, s: $i > $o).
  thf(t_decl, type, t: $i > $o). thf(u_decl, type, u: $i > $o).
  thf(v_decl, type, v: $i > $o). thf(w_decl, type, w: $i > $o).
  thf(z_decl, type, z: $i > $o). thf(a_decl, type, a: $i).
  thf(ax, axiom, ! [X: $i]: (((p @ X) & (q @ X) & (r @ X)) | ((s @ X) & (t @ X) & (u @ X))
                              | ((v @ X) & (w @ X) & (z @ X)))).
  thf(n1, axiom, ~ (p @ a)). thf(n2, axiom, ~ (t @ a)).
  """

  describe "formula renaming" do
    test "is off by default and shrinks the CNF when enabled" do
      lowered = lower(@dnf)
      {arena0, plain} = Clausifier.clausify(lowered)
      {arena, renamed, info} = Clausifier.clausify_with_info(lowered, renaming: true)

      assert length(plain) == 27 + 2
      assert length(renamed) < length(plain)
      assert info.definitions > 0 and info.cnf_truncated == 0
      assert [_ | _] = def_names(arena, renamed)
      assert def_names(arena0, plain) == []
    end

    test "a threshold above the gain disables renaming" do
      lowered = lower(@dnf)

      {_arena, _cls, info} =
        Clausifier.clausify_with_info(lowered, renaming: true, renaming_threshold: 1_000)

      assert info.definitions == 0
    end

    test "definition symbols are content-addressed and shared" do
      twice =
        String.replace(
          @dnf,
          "thf(n1,",
          "thf(ax2, axiom, ! [Y: $i]: (((p @ Y) & (q @ Y) & (r @ Y)) | ((s @ Y) & (t @ Y) & (u @ Y)) | ((v @ Y) & (w @ Y) & (z @ Y)))).\nthf(n1,"
        )

      {arena1, cls1, info1} = Clausifier.clausify_with_info(lower(@dnf), renaming: true)
      {arena2, cls2, info2} = Clausifier.clausify_with_info(lower(twice), renaming: true)

      # a variant of the same formula reuses the symbols and adds no definitions
      assert Enum.sort(def_names(arena1, cls1)) == Enum.sort(def_names(arena2, cls2))
      assert info1.definitions == info2.definitions

      # a different problem order (other symbol ids) yields the same names
      shuffled =
        String.replace(@dnf, "thf(p_decl, type, p: $i > $o).", "") <>
          "thf(p_decl, type, p: $i > $o).\n"

      {arena3, cls3} = Clausifier.clausify(lower(shuffled), renaming: true)
      assert Enum.sort(def_names(arena1, cls1)) == Enum.sort(def_names(arena3, cls3))
      assert Enum.all?(def_names(arena1, cls1), &(&1 =~ ~r/^def_[0-9a-f]{16}$/))
    end

    test "renamed refutation passes the kernel; satisfiable input stays unrefuted" do
      unsat = @dnf <> "thf(n3, axiom, ~ (w @ a)).\n"
      {arena, clauses} = Clausifier.clausify(lower(unsat), renaming: true)
      assert def_names(arena, clauses) != []
      assert_kernel_refutation(arena, clauses)

      {arena, clauses} = Clausifier.clausify(lower(@dnf), renaming: true)
      refute_refutation(arena, clauses)
    end

    test "conjectures are renamed too and prove through prove_clauses" do
      src = """
      thf(p_decl, type, p: $o). thf(q_decl, type, q: $o). thf(r_decl, type, r: $o).
      thf(s_decl, type, s: $o). thf(t_decl, type, t: $o). thf(u_decl, type, u: $o).
      thf(a1, axiom, ~ p). thf(a2, axiom, ~ s). thf(a3, axiom, ~ t).
      thf(c, conjecture, ((~ p) | (~ q)) & ((~ r) | (~ s)) & ((~ t) | (~ u))).
      """

      {arena, clauses, info} = Clausifier.clausify_with_info(lower(src), renaming: true)
      assert info.definitions > 0
      assert_kernel_refutation(arena, clauses)
    end

    test "definition names print as valid TPTP and re-lower" do
      {arena, clauses} = Clausifier.clausify(lower(@dnf), renaming: true)
      [name | _] = def_names(arena, clauses)

      thf = ThfPrinter.problem(arena, clauses)
      assert thf =~ ~r/type, #{name}: \(?\$i > \$o/
      assert {:ok, relowered} = TptpLower.from_string(thf)
      assert length(relowered.axioms) == length(clauses)

      assert TffPrinter.problem(arena, clauses) =~ name
    end

    test "miniscoped renaming drops locally quantified variables from def symbol arity" do
      src = """
      thf(p_decl, type, p: $i > $o). thf(q_decl, type, q: $i > $o).
      thf(r_decl, type, r: $i > $o). thf(s_decl, type, s: $i > $o).
      thf(t_decl, type, t: $i > $o). thf(u_decl, type, u: $i > $o).
      thf(ax, axiom,
        (! [X: $i]: ((p @ X) & (q @ X) & (r @ X))) |
        (! [Y: $i]: ((s @ Y) & (t @ Y) & (u @ Y)))).
      """

      {arena, clauses} = Clausifier.clausify(lower(src), renaming: true, renaming_threshold: 0)
      [name | _] = def_names(arena, clauses)
      thf = ThfPrinter.problem(arena, clauses)
      # Disjuncts share no free variables, so the Tseitin symbol must be 0-ary `$o`.
      assert thf =~ ~r/type, #{name}: \$o\)/
    end

    test "mutual recursion between axiom equivalences is kept as axioms instead of cyclic unfolding" do
      src = """
      thf(lt_t, type, lt: $i > $i > $o).
      thf(le_t, type, le: $i > $i > $o).
      thf(a_t, type, a: $i). thf(b_t, type, b: $i).
      thf(def_lt, axiom, ! [X: $i, Y: $i]: ((lt @ X @ Y) <=> ((le @ X @ Y) & (X != Y)))).
      thf(def_le, axiom, ! [X: $i, Y: $i]: ((le @ X @ Y) <=> ((lt @ X @ Y) | (X = Y)))).
      thf(fact, axiom, lt @ a @ b).
      thf(conj, conjecture, lt @ a @ b).
      """

      {_arena, _clauses, info} = Clausifier.clausify_with_info(lower(src))
      # Goal must remain a single unit literal `~ (lt @ a @ b)`, not corrupted by cyclic unfolding.
      assert MapSet.size(info.goal_clauses) == 1
      [goal] = MapSet.to_list(info.goal_clauses)
      assert MapSet.size(goal) == 1
    end

    test "top-level conjecture implication chain peels hypotheses before SInE and goal tracking" do
      src = """
      thf(p_t, type, p: $o). thf(q_t, type, q: $o). thf(r_t, type, r: $o).
      thf(h1_t, type, h1: $o). thf(h2_t, type, h2: $o).
      thf(h1_def, definition, h1 = (p => q)).
      thf(h2_def, definition, h2 = (q => r)).
      thf(conj, conjecture, h1 => (h2 => (p => r))).
      """

      {_arena, clauses, info} =
        Clausifier.clausify_with_info(lower(src), peel_conjecture: true)
      # Only `~r` is the peeled goal clause; `h1`, `h2`, `p` are hypotheses.
      assert MapSet.size(info.goal_clauses) == 1
      assert length(clauses) == 4
    end

    test "max_unfolded_size keeps huge object defs opaque while promoting beta-small defs" do
      src = """
      thf(e_is_t, type, e_is: $i > $i > $i > $o).
      thf(big_t, type, big: $i).
      thf(n_is_t, type, n_is: $i > $i > $o).
      thf(f_t, type, f: $i > $i > $i).
      thf(a_t, type, a: $i). thf(b_t, type, b: $i).
      thf(def_e_is, definition, e_is = (^ [T: $i, X: $i, Y: $i]: (X = Y))).
      thf(def_big, definition, big = (f @ (f @ (f @ a @ a) @ (f @ a @ a)) @ (f @ (f @ a @ a) @ (f @ a @ a)))).
      thf(def_n_is, definition, n_is = (e_is @ big)).
      thf(conj, conjecture, n_is @ a @ a).
      """

      {arena, _clauses, info} =
        Clausifier.clausify_with_info(lower(src), max_unfolded_size: 10)

      [goal] = MapSet.to_list(info.goal_clauses)
      # `n_is = e_is @ big` beta-reduces to `^X: ^Y: X = Y`, so the goal is `~(a = a)`.
      assert Astraea.Tstp.clause_key(arena, goal) == "neg (a = a)"
    end

    test "unfold: :none keeps definitions pointwise without inlining" do
      src = """
      thf(lt_t, type, lt: $i > $i > $o).
      thf(add_t, type, add: $i > $i > $i).
      thf(a_t, type, a: $i). thf(b_t, type, b: $i).
      thf(def_lt, axiom, lt = (^ [X: $i, Y: $i]: (? [K: $i]: ((add @ X @ K) = Y)))).
      thf(ax, axiom, lt @ a @ b).
      thf(conj, conjecture, lt @ a @ b).
      """

      {arena, _clauses, info} = Clausifier.clausify_with_info(lower(src), unfold: :none)
      [goal] = MapSet.to_list(info.goal_clauses)
      assert Astraea.Tstp.clause_key(arena, goal) == "neg ((lt @ a) @ b)"
    end

    test "lift_lambdas: true lifts nested lambdas to lam_<hash> with pointwise defining clauses" do
      src = """
      thf(h_t, type, h: ($i > $o) > $o).
      thf(p_t, type, p: $i > $o).
      thf(q_t, type, q: $i > $o).
      thf(a_t, type, a: $i).
      thf(ax1, axiom, ! [F: $i > $o]: ((h @ F) => (F @ a))).
      thf(ax2, axiom, h @ (^ [X: $i]: ((p @ X) & (q @ X)))).
      thf(conj, conjecture, p @ a).
      """

      {arena, clauses, _info} = Clausifier.clausify_with_info(lower(src), lift_lambdas: true)
      keys = Enum.map(clauses, &Astraea.Tstp.clause_key(arena, &1))
      refute Enum.any?(keys, &String.contains?(&1, "^ ["))
      assert Enum.any?(keys, &String.contains?(&1, "lam_"))
      assert {:proved, steps, stats} = Prover.prove_clauses(arena, clauses, timeout_ms: 3_000)
      assert :ok = ProofChecker.verify_refutation(stats.arena, steps)
    end

    test "rename_shared: true collapses repeated quantified subformulas with LCF verification" do
      src = """
      thf(c0_t, type, c0: $i).
      thf(f_t, type, f: $i > $i).
      thf(a_t, type, a: $i).
      thf(conj, conjecture,
        ((! [R: $i > $o]: (((R @ c0) & (! [X: $i]: ((R @ X) => (R @ (f @ X))))) => (R @ a)))
         => (! [R: $i > $o]: (((R @ c0) & (! [X: $i]: ((R @ X) => (R @ (f @ X))))) => (R @ (f @ a)))))).
      """

      {arena, clauses, _info} =
        Clausifier.clausify_with_info(lower(src), rename_shared: true, renaming: true)

      keys = Enum.map(clauses, &Astraea.Tstp.clause_key(arena, &1))
      assert Enum.any?(keys, &String.contains?(&1, "sub_"))

      assert {:proved, steps, stats} =
               Prover.prove_clauses(arena, clauses,
                 ordered: true,
                 literal_selection: :neg_max,
                 timeout_ms: 3_000
               )

      assert :ok = ProofChecker.verify_refutation(stats.arena, steps)
    end
  end

  describe "Andrews equality" do
    @andrews """
    thf(a_decl, type, a: $i). thf(b_decl, type, b: $i).
    thf(c, conjecture, ! [Q: $i > $i > $o]: ((! [X: $i]: (Q @ X @ X)) => (Q @ a @ b))).
    """

    test "rewrites the formula to an equation" do
      {arena, clauses} = Clausifier.clausify(lower(@andrews))
      a = Arena.lookup_const(arena, "a", :i)
      b = Arena.lookup_const(arena, "b", :i)

      eqs =
        for {:neg, atom} <- Enum.concat(clauses),
            match?({6, _, _, _, _}, Arena.get_node(arena, atom)),
            do: atom

      assert [eq] = eqs
      assert {6, _, _, l, r} = Arena.get_node(arena, eq)
      assert Enum.sort([l, r]) == Enum.sort([a, b])

      {arena0, clauses0} = Clausifier.clausify(lower(@andrews), andrews_eq: false)

      refute Enum.any?(Enum.concat(clauses0), fn {_p, atom} ->
               match?({6, _, _, _, _}, Arena.get_node(arena0, atom))
             end)
    end

    test "refutation with a = b passes the kernel; without it nothing is refuted" do
      {arena, clauses} = Clausifier.clausify(lower(@andrews <> "thf(ab, axiom, a = b).\n"))
      assert_kernel_refutation(arena, clauses)

      {arena, clauses} = Clausifier.clausify(lower(@andrews))
      refute_refutation(arena, clauses)
    end

    test "clause-level rewrite adds the instance and keeps the clause" do
      src = """
      thf(c_decl, type, c: $i). thf(d_decl, type, d: $i). thf(e_decl, type, e: $i).
      thf(ax, axiom, ! [X: $i > $i > $o]: ((X @ c @ c) => (X @ d @ e))).
      thf(ne, axiom, d != e).
      """

      {arena, clauses, info} = Clausifier.clausify_with_info(lower(src))
      assert info.andrews_instances == 1
      {_arena, clauses0} = Clausifier.clausify(lower(src), andrews_eq: false)
      assert Enum.all?(clauses0, &(&1 in clauses))
      assert_kernel_refutation(arena, clauses)
    end

    test "the instance alone would lose the refutation, so the original stays" do
      # `X := ^ [Y, Z]: Y = c & Z = c` refutes this; the Andrews instance `d = d` is valid.
      src = """
      thf(c_decl, type, c: $i). thf(d_decl, type, d: $i).
      thf(ax, axiom, ! [X: $i > $i > $o]: ((X @ c @ c) => (X @ d @ d))).
      thf(ne, axiom, c != d).
      """

      {_arena, clauses, info} = Clausifier.clausify_with_info(lower(src))
      {_arena, clauses0} = Clausifier.clausify(lower(src), andrews_eq: false)
      assert info.andrews_instances == 0
      assert Enum.all?(clauses0, &(&1 in clauses))
      assert length(clauses) == length(clauses0)
    end
  end

  describe "relevance filter" do
    # A chain `c -> h1 -> h2` reaches the goal symbols; `junk*` axioms share no symbol.
    defp rf_problem(extra_junk) do
      decls =
        for s <- ~w(c h1 h2 g), do: "thf(#{s}_decl, type, #{s}: $i > $o).\n"

      junk =
        for i <- 1..extra_junk do
          "thf(j#{i}_decl, type, j#{i}: $i > $o).\nthf(junk#{i}, axiom, ! [X: $i]: ((j#{i} @ X) => ((j#{i} @ X) | (j#{rem(i, extra_junk) + 1} @ X)))).\n"
        end

      Enum.join(decls) <>
        "thf(a_decl, type, a: $i).\n" <>
        Enum.join(junk) <>
        """
        thf(r1, axiom, c @ a).
        thf(r2, axiom, ! [X: $i]: ((c @ X) => (h1 @ X))).
        thf(r3, axiom, ! [X: $i]: ((h1 @ X) => (h2 @ X))).
        thf(r4, axiom, ! [X: $i]: ((h2 @ X) => (g @ X))).
        thf(goal, conjecture, g @ a).
        """
    end

    test "keeps the relevant chain and drops unrelated axioms" do
      lowered = lower(rf_problem(20))

      {arena, clauses, info} =
        Clausifier.clausify_with_info(lowered, relevance_filter: %{}, sine_limit: nil)

      assert info.axioms_dropped == 20
      assert_kernel_refutation(arena, clauses)

      {_arena, _clauses, info} = Clausifier.clausify_with_info(lowered, sine_limit: nil)
      assert info.axioms_dropped == 0
    end

    test "parameters follow Leo-III" do
      assert RelevanceFilter.params(%{}, 100) == {0.56, 2.35}
      assert RelevanceFilter.params(%{passmark: 0.7}, 100) == {0.7, 2.35}
      assert RelevanceFilter.params(:auto, 10) == :all
      assert RelevanceFilter.params(:auto, 150) == {0.60, 2.35}

      {_arena, _clauses, info} =
        Clausifier.clausify_with_info(lower(rf_problem(5)),
          relevance_filter: :auto,
          sine_limit: nil
        )

      assert info.axioms_dropped == 0
    end

    test "a high passmark can cut the chain; a symbol-free conjecture keeps everything" do
      lowered = lower(rf_problem(20))

      {arena, clauses, info} =
        Clausifier.clausify_with_info(lowered,
          relevance_filter: %{passmark: 0.99, aging: 100.0},
          sine_limit: nil
        )

      assert info.axioms_dropped > 20
      refute_refutation(arena, clauses)

      trivial =
        String.replace(
          rf_problem(20),
          "thf(goal, conjecture, g @ a).",
          "thf(goal, conjecture, $true)."
        )

      {_arena, _clauses, info} =
        Clausifier.clausify_with_info(lower(trivial), relevance_filter: %{}, sine_limit: nil)

      assert info.axioms_dropped == 0
    end

    test "definitions are delta-expanded" do
      src =
        rf_problem(20)
        |> String.replace("thf(r4, axiom, ! [X: $i]: ((h2 @ X) => (g @ X))).", """
        thf(gg_decl, type, gg: $i > $o).
        thf(gg_def, definition, gg = (^ [X: $i]: (g @ X))).
        thf(r4, axiom, ! [X: $i]: ((h2 @ X) => (g @ X))).
        """)
        |> String.replace("thf(goal, conjecture, g @ a).", "thf(goal, conjecture, gg @ a).")

      {arena, clauses, info} =
        Clausifier.clausify_with_info(lower(src), relevance_filter: %{}, sine_limit: nil)

      assert info.axioms_dropped == 20
      assert_kernel_refutation(arena, clauses)
    end
  end
end
