module

public import Mathlib
public import Vega.Costs
public import Vega.Portfolio
public import Vega.CitedResults

@[expose] public section

/-!
# Steps of the strategies of the portfolio, from the operations they make

`Vega.Portfolio` takes a linear bound for each strategy as a hypothesis. This module proves the two
kinds of bound that the strategies of Furones need, from the structure of their code:

* A strategy that is a list of operations, each of which is a pass over the vertices or a scan of
  the adjacency lists of a set of vertices (`Op`), takes at most `|ops| (n + 2m)` steps
  (`opsSteps_le`). The strategies that sweep the vertices by buckets (greedy coverage, witnesses,
  ownership, reverse delete, the tree dynamic program, the double cover, the completion and the
  pruning of `union_reprune`, the passes of `seed_and_complete`) are lists of a constant number of
  such operations: a bucket priority queue with lazy entries pushes a vertex once for the initial
  gain and once for every decrement of its gain, and the decrements happen while the adjacency list
  of a newly dominated vertex is scanned, which is one `Op.scan` of the set of dominated vertices.
* A search that stops by a work counter (the weighted swap search of `furones/weighted_search.py`)
  starts an iteration only while the counter is at most the limit, so it takes at most the
  initialization, plus the limit, plus one iteration (`capped_work_le`, `swap_steps_le`); with
  linear initialization, limit and iteration costs the work is linear.

`portfolio_steps_proved` combines them with the bound `(s + 4)(4n + 8m)` of `c0`: the steps of the
whole portfolio are at most a constant times `n + m` when every strategy is a list of at most `k i`
operations or a capped search with iterations of cost at most `d j (n + m)`.

What the module does not prove is that the Python code of a strategy is the list of operations, or
the loop with the cost, that its hypotheses name. That is read from the code and measured: the
counter of `furones/steps.py` counts every read of the graph, the work counters returned by
`union_reprune` and by the swap search count the steps made on the index lists, and
`car/car_portfolio_steps.py` reports the steps of each strategy.
-/

namespace Vega

open Finset

/-- An operation of a strategy: a pass over all vertices, or the scan of the adjacency lists of the
vertices of a set. -/
inductive Op (V : Type*) where
  | vertices : Op V
  | scan (I : Finset V) : Op V

/-- The steps of an operation: `n` for a pass over the vertices; for a scan, one for every vertex of
the set and one for every adjacency entry read. -/
def opCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Op V → ℕ
  | .vertices => Fintype.card V
  | .scan I => I.card + scanCost G I

/-- The steps of a strategy that makes the operations of the list `ops`. -/
def opsSteps {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ops : List (Op V)) : ℕ :=
  (ops.map (opCost G)).sum

/-- An operation takes at most `n + 2m` steps. -/
theorem opCost_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (op : Op V) :
    opCost G op ≤ Fintype.card V + 2 * G.edgeFinset.card := by
  cases op with
  | vertices =>
    simp only [opCost]
    omega
  | scan I =>
    simp only [opCost]
    have h1 := scanCost_le G I
    have h2 : I.card ≤ Fintype.card V := card_le_univ I
    omega

/-- A strategy that makes `|ops|` operations takes at most `|ops| (n + 2m)` steps. -/
theorem opsSteps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ops : List (Op V)) :
    opsSteps G ops ≤ ops.length * (Fintype.card V + 2 * G.edgeFinset.card) := by
  induction ops with
  | nil => simp [opsSteps]
  | cons op ops ih =>
    have h := opCost_le G op
    simp only [opsSteps, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [add_mul, one_mul]
    omega

/-- A loop that starts an iteration only while the work so far is at most `limit`, and whose
iterations cost at most `a`, does at most `limit + a` work. -/
theorem capped_work_le (cost : ℕ → ℕ) (a limit k : ℕ) (hcost : ∀ i, cost i ≤ a)
    (hstart : ∀ i < k, ∑ j ∈ range i, cost j ≤ limit) :
    ∑ j ∈ range k, cost j ≤ limit + a := by
  cases k with
  | zero => simp
  | succ k =>
    rw [sum_range_succ]
    have h1 := hstart k (Nat.lt_succ_self k)
    have h2 := hcost k
    omega

/-- The weighted swap search: an initialization of at most `c N` steps, iterations of at most `a N`
steps, each started only while the work so far is at most `b N`, where `N = n + m`. Its work is at
most `(c + b + a) N`. -/
theorem swap_steps_le (N init b a c k : ℕ) (cost : ℕ → ℕ)
    (hinit : init ≤ c * N) (hcost : ∀ i, cost i ≤ a * N)
    (hstart : ∀ i < k, init + ∑ j ∈ range i, cost j ≤ b * N) :
    init + ∑ j ∈ range k, cost j ≤ (c + b + a) * N := by
  cases k with
  | zero =>
    simp only [sum_range_zero, add_zero, add_mul]
    omega
  | succ k =>
    rw [sum_range_succ]
    have h1 := hstart k (Nat.lt_succ_self k)
    have h2 := hcost k
    simp only [add_mul]
    omega

/-- A sum of steps, each at most `d j * N`, is at most `(∑ d j) * N`. -/
theorem sum_steps_le {ι : Type*} (T : Finset ι) (steps d : ι → ℕ) (N : ℕ)
    (h : ∀ j ∈ T, steps j ≤ d j * N) :
    ∑ j ∈ T, steps j ≤ (∑ j ∈ T, d j) * N := by
  calc ∑ j ∈ T, steps j ≤ ∑ j ∈ T, d j * N := sum_le_sum h
    _ = (∑ j ∈ T, d j) * N := (sum_mul T d N).symm

/-- The steps of the portfolio are linear in `n + m`: `c0` takes at most `(s + 4)(4n + 8m)`
steps, each strategy `i` of `S` is a list of at most `k i` operations, and each search `j` of `T`
takes at most `d j (n + m)` steps (`swap_steps_le`). -/
theorem portfolio_steps_proved {V ι κ : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset ι) (ops : ι → List (Op V)) (k : ι → ℕ)
    (hk : ∀ i ∈ S, (ops i).length ≤ k i) (T : Finset κ) (work d : κ → ℕ)
    (hd : ∀ j ∈ T, work j ≤ d j * (Fintype.card V + G.edgeFinset.card))
    (s c0 : ℕ) (h0 : c0 ≤ (s + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card)) :
    c0 + ∑ i ∈ S, opsSteps G (ops i) + ∑ j ∈ T, work j ≤
      (8 * (s + 4) + ∑ i ∈ S, 2 * k i + ∑ j ∈ T, d j) *
        (Fintype.card V + G.edgeFinset.card) := by
  have hS : ∀ i ∈ S, opsSteps G (ops i) ≤
      (2 * k i) * (Fintype.card V + G.edgeFinset.card) := by
    intro i hi
    have h1 := opsSteps_le G (ops i)
    have h2 : (ops i).length * (Fintype.card V + 2 * G.edgeFinset.card) ≤
        k i * (Fintype.card V + 2 * G.edgeFinset.card) :=
      Nat.mul_le_mul_right _ (hk i hi)
    have h3 : k i * (Fintype.card V + 2 * G.edgeFinset.card) ≤
        k i * (2 * (Fintype.card V + G.edgeFinset.card)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h4 : k i * (2 * (Fintype.card V + G.edgeFinset.card)) =
        (2 * k i) * (Fintype.card V + G.edgeFinset.card) := by ring
    omega
  have A : c0 + ∑ i ∈ S, opsSteps G (ops i) ≤
      (8 * (s + 4) + ∑ i ∈ S, 2 * k i) * (Fintype.card V + G.edgeFinset.card) :=
    portfolio_steps_linear S (fun i => opsSteps G (ops i)) (fun i => 2 * k i)
      (Fintype.card V) (G.edgeFinset.card) s c0 h0 hS
  have B : ∑ j ∈ T, work j ≤ (∑ j ∈ T, d j) * (Fintype.card V + G.edgeFinset.card) :=
    sum_steps_le T work d _ hd
  have e : (8 * (s + 4) + ∑ i ∈ S, 2 * k i + ∑ j ∈ T, d j) *
      (Fintype.card V + G.edgeFinset.card) =
      (8 * (s + 4) + ∑ i ∈ S, 2 * k i) * (Fintype.card V + G.edgeFinset.card) +
        (∑ j ∈ T, d j) * (Fintype.card V + G.edgeFinset.card) := add_mul _ _ _
  rw [e]
  omega

end Vega
