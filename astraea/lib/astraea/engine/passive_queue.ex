defmodule Astraea.Engine.PassiveQueue do
  @moduledoc """
  Passive (unprocessed) clause set as a multi-priority queue, after Leo-III's
  `MultiPriorityQueue` with weighted round-robin selection (`State.nextUnprocessed`).

  Every priority is a `:gb_sets` ordered by `{key, id}`; selection takes `weight`
  clauses from one priority before moving on to the next, so `[score: 3, age: 1]`
  is the classic pick-given ratio of three best-scored clauses per oldest one.
  Insertion, selection and removal are O(p log n) for p priorities.

  The `:learned` priority orders by `item.learned`, the negated logit of
  `Astraea.Engine.ClauseModel`; `insert/2` computes it with the queue's `scorer`
  for items that do not carry it yet.
  """

  @type key :: :score | :age | :weight | :depth | :goal | :learned | :level
  @type t :: %__MODULE__{
          items: %{non_neg_integer() => map()},
          queues: tuple(),
          schedule: tuple(),
          slot: non_neg_integer(),
          taken: non_neg_integer(),
          scorer: (map() -> number()) | nil
        }

  defstruct items: %{}, queues: {}, schedule: {}, slot: 0, taken: 0, scorer: nil

  @doc """
  A queue selecting by `ratio`, a list of `{priority, weight}` pairs. `scorer`
  computes the `:learned` key of an item.
  """
  @spec new([{key(), pos_integer()}], (map() -> number()) | nil) :: t()
  def new(ratio \\ [score: 3, age: 1], scorer \\ nil) when ratio != [] do
    %__MODULE__{
      queues: ratio |> Enum.map(fn _ -> :gb_sets.empty() end) |> List.to_tuple(),
      schedule: List.to_tuple(ratio),
      scorer: if(Keyword.has_key?(ratio, :learned), do: scorer)
    }
  end

  @spec size(t()) :: non_neg_integer()
  def size(%__MODULE__{items: items}), do: map_size(items)

  @spec empty?(t()) :: boolean()
  def empty?(%__MODULE__{items: items}), do: map_size(items) == 0

  @spec member?(t(), non_neg_integer()) :: boolean()
  def member?(%__MODULE__{items: items}, id), do: is_map_key(items, id)

  @spec insert(t(), map()) :: t()
  def insert(%__MODULE__{scorer: scorer} = q, item)
      when scorer != nil and not is_map_key(item, :learned),
      do: insert(q, Map.put(item, :learned, scorer.(item)))

  def insert(%__MODULE__{} = q, item) do
    %{
      q
      | items: Map.put(q.items, item.id, item),
        queues: insert_queues(q.queues, q.schedule, item, 0, tuple_size(q.schedule))
    }
  end

  @doc "Removes the clauses with the given ids (absent ids are ignored)."
  @spec delete(t(), Enumerable.t()) :: t()
  def delete(%__MODULE__{} = q, ids) do
    items = Map.drop(q.items, ids)

    if map_size(items) == 0 and map_size(q.items) > 0 do
      %{q | items: items, queues: Tuple.duplicate(:gb_sets.empty(), tuple_size(q.queues))}
    else
      %{q | items: items}
    end
  end

  @doc "Pops the next given clause according to the selection schedule."
  @spec pop(t()) :: {map(), t()} | :empty
  def pop(%__MODULE__{items: items}) when map_size(items) == 0, do: :empty

  def pop(%__MODULE__{} = q) do
    {key, weight} = elem(q.schedule, q.slot)
    {item, slot_queue, items} = pop_live(elem(q.queues, q.slot), q.items, key)

    queues =
      if map_size(items) == 0 do
        Tuple.duplicate(:gb_sets.empty(), tuple_size(q.queues))
      else
        put_elem(q.queues, q.slot, slot_queue)
      end

    q =
      if q.taken + 1 >= weight do
        %{q | items: items, queues: queues, slot: rem(q.slot + 1, tuple_size(q.schedule)), taken: 0}
      else
        %{q | items: items, queues: queues, taken: q.taken + 1}
      end

    {item, q}
  end

  @doc "The `n` best clauses of the first priority, without removing them."
  @spec take_best(t(), non_neg_integer()) :: [map()]
  def take_best(%__MODULE__{}, 0), do: []
  def take_best(%__MODULE__{items: items}, _n) when map_size(items) == 0, do: []

  def take_best(%__MODULE__{} = q, n) when n > 0 do
    {key, _w} = elem(q.schedule, 0)
    iter = :gb_sets.iterator(elem(q.queues, 0))
    take_best_iter(iter, q.items, key, n, [])
  end

  @spec to_list(t()) :: [map()]
  def to_list(%__MODULE__{items: items}), do: Map.values(items)

  defp insert_queues(queues, _schedule, _item, i, size) when i == size, do: queues

  defp insert_queues(queues, schedule, item, i, size) do
    {key, _w} = elem(schedule, i)
    queue = :gb_sets.add({priority(key, item), item.id}, elem(queues, i))
    insert_queues(put_elem(queues, i, queue), schedule, item, i + 1, size)
  end

  defp pop_live(queue, items, key) do
    {{prio, id}, rest} = :gb_sets.take_smallest(queue)

    case Map.fetch(items, id) do
      {:ok, item} ->
        if prio == priority(key, item) do
          {item, rest, Map.delete(items, id)}
        else
          pop_live(rest, items, key)
        end

      :error ->
        pop_live(rest, items, key)
    end
  end

  defp take_best_iter(_iter, _items, _key, 0, acc), do: Enum.reverse(acc)

  defp take_best_iter(iter, items, key, rem_n, acc) do
    case :gb_sets.next(iter) do
      :none ->
        Enum.reverse(acc)

      {{prio, id}, next_iter} ->
        case Map.fetch(items, id) do
          {:ok, item} ->
            if prio == priority(key, item) do
              take_best_iter(next_iter, items, key, rem_n - 1, [item | acc])
            else
              take_best_iter(next_iter, items, key, rem_n, acc)
            end

          :error ->
            take_best_iter(next_iter, items, key, rem_n, acc)
        end
    end
  end

  # Ties go to the newest clause (its id is larger), except in the age queue.
  defp priority(:score, item), do: {item.score, -item.id}
  defp priority(:age, item), do: item.id
  # Clauses derived from the negated conjecture first, each group by score.
  defp priority(:goal, item), do: {if(Map.get(item, :goal), do: 0, else: 1), item.score, -item.id}
  defp priority(:weight, item), do: {item.weight, -item.id}
  defp priority(:depth, item), do: {item.depth, -item.id}
  defp priority(:learned, item), do: {Map.get(item, :learned, 0.0), -item.id}
  # Premise level first (`Astraea.Prover`'s `:level_weight`), then score.
  defp priority(:level, item), do: {Map.get(item, :level, 0), item.score, -item.id}
end
