defmodule Astraea.Calculus.Choice do
  @moduledoc """
  Hilbert choice (Leo-III `Choice` / `ChoiceControl.instantiateChoice`).

  The choice operator is the constant `"$choice"` of type `(T > $o) > T`, one constant
  per type `T` under the same name (interface agreed with the input agent). For every
  term `$choice @ P` occurring in a clause, the choice rule adds the instance

      ~(P @ X) | P @ ($choice @ P)

  of the axiom of choice, which the kernel checks as a `{:choice, id, P, X}` step
  (`Astraea.ProofChecker.choice_instance/3`).

  Also supports user-defined choice functions (Leo-III `detectChoiceClause`).
  Axiom clauses of the form:

      ~(P @ X) | P @ (F @ P)    or    P @ (F @ P) | ~(P @ X)

  are detected and registered. Occurrences of `F @ P` generate instances of the axiom
  instantiated with `P := pred` via kernel `:subst` steps.
  """

  alias Astraea.Arena
  alias Astraea.Calculus.Terms

  @name "$choice"
  @tag_fvar 3
  @tag_eq 6

  @doc "The name of the choice constant."
  @spec name() :: String.t()
  def name, do: @name

  @doc """
  Detects whether a clause literal set represents a higher-order choice axiom:

      ~(P @ X) | P @ (F @ P)    or    P @ (F @ P) | ~(P @ X)

  where `P` and `X` are distinct free variables, `X: T`, `P: T > $o`, and `F` is a
  function term of type `(T > $o) > T`.
  """
  @spec detect_axiom(Arena.t(), Astraea.ProofChecker.clause()) ::
          {:ok,
           %{
             choice_head: Arena.term_id(),
             pred_fvar_id: non_neg_integer(),
             witness_fvar_id: non_neg_integer(),
             dom_ty: Arena.type_id()
           }}
          | :none
  def detect_axiom(%Arena{} = arena, lits) do
    case Enum.sort_by(MapSet.to_list(lits), &elem(&1, 0)) do
      [{:neg, neg_atom}, {:pos, pos_atom}] ->
        with false <- eq_atom?(arena, neg_atom),
             false <- eq_atom?(arena, pos_atom),
             {p_fvar, [x_fvar]} <- Terms.spine(arena, neg_atom),
             true <- Terms.fvar?(arena, p_fvar) and Terms.fvar?(arena, x_fvar),
             true <- p_fvar != x_fvar,
             {@tag_fvar, _, p_ty, p_var_id, _} <- Arena.get_node(arena, p_fvar),
             {@tag_fvar, _, x_ty, x_var_id, _} <- Arena.get_node(arena, x_fvar),
             {:arrow, dom_ty, o_ty} <- Arena.type_def(arena, p_ty),
             true <- o_ty == Arena.ty_o() and x_ty == dom_ty,
             {^p_fvar, [f_app]} <- Terms.spine(arena, pos_atom),
             {f_head, [^p_fvar]} <- Terms.spine(arena, f_app),
             true <- f_head != p_fvar and f_head != x_fvar,
             f_ty <- Arena.type_of(arena, f_head),
             {:arrow, ^p_ty, ^dom_ty} <- Arena.type_def(arena, f_ty) do
          {:ok,
           %{
             choice_head: f_head,
             pred_fvar_id: p_var_id,
             witness_fvar_id: x_var_id,
             dom_ty: dom_ty
           }}
        else
          _ -> :none
        end

      _ ->
        :none
    end
  end

  defp eq_atom?(arena, atom) do
    match?({@tag_eq, _, _, _, _}, Arena.get_node(arena, atom))
  end

  @doc """
  The closed choice arguments `P` of all occurrences of choice operator applications in `lits`.
  Returns a list of `{operator, pred}` tuples, where `operator` is `:builtin` for `"$choice"`
  or the `term_id` of a user-defined choice function.
  """
  @spec predicates(Arena.t(), Astraea.ProofChecker.clause(), Enumerable.t()) ::
          [{:builtin | Arena.term_id(), Arena.term_id()}]
  def predicates(%Arena{} = arena, lits, choice_heads \\ []) do
    heads_set = MapSet.new(choice_heads)

    lits
    |> Enum.reduce(MapSet.new(), fn {_pol, atom}, acc ->
      collect(arena, atom, heads_set, acc)
    end)
    |> MapSet.to_list()
  end

  @doc """
  Free variables of a choice type `(T > $o) > T` that occur applied in `lits`, as
  `{var_id, choice_ty}` (E `choice_inst`, Leo-III `instantiateChoice` on flexible
  heads). Instantiating such a variable with a choice operator lets the choice rule
  fire on the resulting `eps @ P` occurrences.
  """
  @spec flex_vars(Arena.t(), Astraea.ProofChecker.clause()) ::
          [{non_neg_integer(), Arena.type_id()}]
  def flex_vars(%Arena{} = arena, lits) do
    lits
    |> Enum.reduce(MapSet.new(), fn {_pol, atom}, acc -> collect_flex(arena, atom, acc) end)
    |> MapSet.to_list()
  end

  defp collect_flex(arena, term_id, acc) do
    case Terms.view(arena, term_id) do
      {:rigid, _head, children} ->
        Enum.reduce(children, acc, fn {c, _}, a -> collect_flex(arena, c, a) end)

      {:flex, f, [_ | _] = args} ->
        {@tag_fvar, _, ty, var_id, _} = Arena.get_node(arena, f)
        acc = if choice_type?(arena, ty), do: MapSet.put(acc, {var_id, ty}), else: acc
        Enum.reduce(args, acc, &collect_flex(arena, &1, &2))

      {:flex, _f, []} ->
        acc

      {:lam, _dom, body} ->
        collect_flex(arena, body, acc)
    end
  end

  @doc """
  Applied free variables of a curried binary choice type `(T1 > T2 > $o) > T1` or
  `(T1 > T2 > $o) > T2` occurring in `lits`, as `{var_id, t1, t2, pos}` where `pos`
  is `:first`, `:second`, or `:both` (when `T1 == T2`).
  """
  @spec binary_flex_vars(Arena.t(), Astraea.ProofChecker.clause()) ::
          [{non_neg_integer(), Arena.type_id(), Arena.type_id(), :first | :second | :both}]
  def binary_flex_vars(%Arena{} = arena, lits) do
    lits
    |> Enum.reduce(MapSet.new(), fn {_pol, atom}, acc -> collect_bin_flex(arena, atom, acc) end)
    |> MapSet.to_list()
  end

  defp collect_bin_flex(arena, term_id, acc) do
    case Terms.view(arena, term_id) do
      {:rigid, _head, children} ->
        Enum.reduce(children, acc, fn {c, _}, a -> collect_bin_flex(arena, c, a) end)

      {:flex, f, [_ | _] = args} ->
        {@tag_fvar, _, ty, var_id, _} = Arena.get_node(arena, f)

        acc =
          case binary_choice_type(arena, ty) do
            {:ok, t1, t2, pos} -> MapSet.put(acc, {var_id, t1, t2, pos})
            :none -> acc
          end

        Enum.reduce(args, acc, &collect_bin_flex(arena, &1, &2))

      {:flex, _f, []} ->
        acc

      {:lam, _dom, body} ->
        collect_bin_flex(arena, body, acc)
    end
  end

  defp binary_choice_type(arena, ty) do
    with {:arrow, r_ty, ret} <- Arena.type_def(arena, ty),
         {:arrow, t1, cod1} <- Arena.type_def(arena, r_ty),
         {:arrow, t2, o} <- Arena.type_def(arena, cod1),
         true <- o == Arena.ty_o() do
      cond do
        ret == t1 and ret == t2 -> {:ok, t1, t2, :both}
        ret == t1 -> {:ok, t1, t2, :first}
        ret == t2 -> {:ok, t1, t2, :second}
        true -> :none
      end
    else
      _ -> :none
    end
  end

  @doc """
  Builds the closed curried binary choice witness terms over `$choice`:
    * `:first`  — `^ [R: T1 > T2 > $o]: $choice_T1 @ (^ [X: T1]: ~ (! [Y: T2]: ~ (R @ X @ Y)))`
    * `:second` — `^ [R: T1 > T2 > $o]: $choice_T2 @ (^ [Y: T2]: R @ (w1 @ R) @ Y)`
  """
  @spec binary_witness(Arena.t(), Arena.type_id(), Arena.type_id(), :first | :second) ::
          {Arena.t(), Arena.term_id()}
  def binary_witness(%Arena{} = arena, t1, t2, pos) do
    {arena, t2_o} = Arena.intern_type(arena, {:arrow, t2, Arena.ty_o()})
    {arena, r_ty} = Arena.intern_type(arena, {:arrow, t1, t2_o})
    {arena, t1_o} = Arena.intern_type(arena, {:arrow, t1, Arena.ty_o()})
    {arena, eps1_ty} = Arena.intern_type(arena, {:arrow, t1_o, t1})
    {arena, eps1} = Arena.mk_const(arena, @name, eps1_ty)

    # Inside `^ [R: r_ty]: ... ^ [X: t1]: ~ (! [Y: t2]: ~ (R @ X @ Y))`:
    # bvar 0 = Y, bvar 1 = X, bvar 2 = R
    {arena, r_b2} = Arena.mk_bvar(arena, 2, r_ty)
    {arena, x_b1} = Arena.mk_bvar(arena, 1, t1)
    {arena, y_b0} = Arena.mk_bvar(arena, 0, t2)
    {arena, rx} = Arena.mk_app(arena, r_b2, x_b1)
    {arena, rxy} = Arena.mk_app(arena, rx, y_b0)
    {arena, not_rxy} = Arena.mk_not(arena, rxy)
    {arena, fa_y} = Arena.mk_forall(arena, t2, not_rxy)
    {arena, ex_y} = Arena.mk_not(arena, fa_y)
    {arena, pred1} = Arena.mk_lam(arena, t1, ex_y)
    {arena, pick1} = Arena.mk_app(arena, eps1, pred1)

    case pos do
      :first ->
        Arena.mk_lam(arena, r_ty, pick1)

      :second ->
        {arena, eps2_ty} = Arena.intern_type(arena, {:arrow, t2_o, t2})
        {arena, eps2} = Arena.mk_const(arena, @name, eps2_ty)
        # Inside `^ [R: r_ty]: $choice_T2 @ (R @ pick1)` — eta-equivalent to `^ [Y]: R @ pick1 @ Y`
        {arena, r_b0} = Arena.mk_bvar(arena, 0, r_ty)
        {arena, r_pick1} = Arena.mk_app(arena, r_b0, pick1)
        {arena, pick2} = Arena.mk_app(arena, eps2, r_pick1)
        Arena.mk_lam(arena, r_ty, pick2)
    end
  end

  @doc """
  Synthesizes functional Hilbert choice witnesses for applied free variables
  `F : A > B` occurring inside a relational literal `R @ arg @ (F @ arg)` or
  `R @ (F @ arg) @ arg` where `R` is closed (no free variables or loose bvars).

  For a negative literal `~(R @ arg @ (F @ arg))`, produces the closed witness
  `^ [V: A]: $choice_B @ (R @ V)`; for positive `R @ arg @ (F @ arg)`, produces
  `^ [V: A]: $choice_B @ (^ [Y: B]: ~(R @ V @ Y))` (and symmetrically when `F @ arg`
  is the first argument of `R`). Returns `{arena, [{var_id, witness_term}]}`.
  """
  @spec skolem_func_witnesses(Arena.t(), Astraea.ProofChecker.clause()) ::
          {Arena.t(), [{non_neg_integer(), Arena.term_id()}]}
  def skolem_func_witnesses(%Arena{} = arena, lits) do
    {arena, pairs} =
      Enum.reduce(lits, {arena, MapSet.new()}, fn {pol, atom}, {ar, acc} ->
        if eq_atom?(ar, atom) do
          {ar, acc}
        else
          case Terms.spine(ar, atom) do
            {head, [arg1, arg2]} ->
              if closed_term?(ar, head) do
                {ar, acc} = check_func_choice(ar, pol, head, arg1, arg2, :second, acc)
                check_func_choice(ar, pol, head, arg2, arg1, :first, acc)
              else
                {ar, acc}
              end

            _ ->
              {ar, acc}
          end
        end
      end)

    {arena, MapSet.to_list(pairs)}
  end

  defp check_func_choice(arena, pol, rel_head, other_arg, f_app, pos, acc) do
    with {f_node, [^other_arg]} <- Terms.spine(arena, f_app),
         true <- Terms.fvar?(arena, f_node),
         {@tag_fvar, _, f_ty, var_id, _} <- Arena.get_node(arena, f_node),
         {:arrow, dom_ty, cod_ty} <- Arena.type_def(arena, f_ty),
         true <- cod_ty != Arena.ty_o() do
      {arena, b_o} = Arena.intern_type(arena, {:arrow, cod_ty, Arena.ty_o()})
      {arena, eps_ty} = Arena.intern_type(arena, {:arrow, b_o, cod_ty})
      {arena, eps} = Arena.mk_const(arena, @name, eps_ty)

      {arena, pred} =
        case {pos, pol} do
          {:second, :neg} ->
            # ^ [V: dom_ty]: $choice @ (R @ V)
            {arena, v_b0} = Arena.mk_bvar(arena, 0, dom_ty)
            Arena.mk_app(arena, rel_head, v_b0)

          {:second, :pos} ->
            # ^ [V: dom_ty]: $choice @ (^ [Y: cod_ty]: ~(R @ V @ Y))
            {arena, v_b1} = Arena.mk_bvar(arena, 1, dom_ty)
            {arena, y_b0} = Arena.mk_bvar(arena, 0, cod_ty)
            {arena, rv} = Arena.mk_app(arena, rel_head, v_b1)
            {arena, rvy} = Arena.mk_app(arena, rv, y_b0)
            {arena, neg_rvy} = Arena.mk_not(arena, rvy)
            Arena.mk_lam(arena, cod_ty, neg_rvy)

          {:first, :neg} ->
            # ^ [V: dom_ty]: $choice @ (^ [Y: cod_ty]: R @ Y @ V)
            {arena, v_b1} = Arena.mk_bvar(arena, 1, dom_ty)
            {arena, y_b0} = Arena.mk_bvar(arena, 0, cod_ty)
            {arena, ry} = Arena.mk_app(arena, rel_head, y_b0)
            {arena, ryv} = Arena.mk_app(arena, ry, v_b1)
            Arena.mk_lam(arena, cod_ty, ryv)

          {:first, :pos} ->
            # ^ [V: dom_ty]: $choice @ (^ [Y: cod_ty]: ~(R @ Y @ V))
            {arena, v_b1} = Arena.mk_bvar(arena, 1, dom_ty)
            {arena, y_b0} = Arena.mk_bvar(arena, 0, cod_ty)
            {arena, ry} = Arena.mk_app(arena, rel_head, y_b0)
            {arena, ryv} = Arena.mk_app(arena, ry, v_b1)
            {arena, neg_ryv} = Arena.mk_not(arena, ryv)
            Arena.mk_lam(arena, cod_ty, neg_ryv)
        end

      {arena, body} = Arena.mk_app(arena, eps, pred)
      {arena, witness} = Arena.mk_lam(arena, dom_ty, body)
      {arena, MapSet.put(acc, {var_id, witness})}
    else
      _ -> {arena, acc}
    end
  end

  defp closed_term?(arena, term_id) do
    {_tag, flags, _ty, _l, _r} = Arena.get_node(arena, term_id)
    Bitwise.band(flags, 2) == 0 and not Arena.has_loose_bvar?(arena, term_id, 0)
  end

  defp choice_type?(arena, ty) do
    with {:arrow, p_ty, t} <- Arena.type_def(arena, ty),
         {:arrow, ^t, o} <- Arena.type_def(arena, p_ty) do
      o == Arena.ty_o()
    else
      _ -> false
    end
  end

  defp collect(arena, term_id, heads_set, acc) do
    acc =
      case Terms.spine(arena, term_id) do
        {head, [pred | _]} ->
          cond do
            Terms.const_named?(arena, head, @name) and not Arena.has_loose_bvar?(arena, pred, 0) ->
              MapSet.put(acc, {:builtin, pred})

            MapSet.member?(heads_set, head) and not Arena.has_loose_bvar?(arena, pred, 0) ->
              MapSet.put(acc, {head, pred})

            true ->
              acc
          end

        _ ->
          acc
      end

    case Terms.view(arena, term_id) do
      {:rigid, _head, children} ->
        Enum.reduce(children, acc, fn {c, _}, a -> collect(arena, c, heads_set, a) end)

      {:flex, _f, args} ->
        Enum.reduce(args, acc, &collect(arena, &1, heads_set, &2))

      {:lam, _dom, body} ->
        collect(arena, body, heads_set, acc)
    end
  end
end
