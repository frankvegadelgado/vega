module

public import Mathlib
public import Vega.SwapSteps
public import Vega.StrategyOps

@[expose] public section

/-!
# The strategies as metered programs

`Vega.StrategyOps` bounds the steps of each strategy from a list of its operations that was read
from the Python. This module writes the strategies themselves: each is a Lean function that returns
its set and the number of steps it takes, with the loops of the Python written as folds over lists
of vertices, and the bound on its steps is proved from that function.

The meter is the one of `furones/steps.py`: reading the closed neighbourhood of `v` costs
`deg v + 1`, and a test of membership costs `1`. Where the Python tests with `all(...)`, which stops
at the first failure, the function charges the whole neighbourhood, which is an upper bound.

Two things are primitives of the model and are not written out: the bucket sort of the vertices by
degree (its order is specified by a stable sort, and its cost is charged as `4 n`, the cost of the
buckets of the Python), and the initial table of domination counts (its values are specified, and its
cost is the cost of the pass that fills it).

Written here: the pruning of `prune_redundant_vertices_dominating`, the four modes of
`reverse_delete_dominating_set` and `greedy_closed_degree_dominating_set`.
-/

namespace Vega

open Finset

/-- A loop of the Python: the step function `f` returns the new state and the steps it took. -/
noncomputable def runLoop {α V : Type*} (f : α → V → α × ℕ) (init : α) (l : List V) : α × ℕ :=
  l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) (init, 0)

theorem foldl_steps_le {α V : Type*} (f : α → V → α × ℕ) (c : V → ℕ)
    (hf : ∀ a v, (f a v).2 ≤ c v) :
    ∀ (l : List V) (p : α × ℕ),
      (l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) p).2 ≤ p.2 + (l.map c).sum := by
  intro l
  induction l with
  | nil => intro p; simp
  | cons v l ih =>
    intro p
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine le_trans (ih _) ?_
    have h := hf p.1 v
    show p.2 + (f p.1 v).2 + (l.map c).sum ≤ p.2 + (c v + (l.map c).sum)
    omega

/-- A loop whose every iteration takes at most `c v` steps takes at most `∑ c v` steps. -/
theorem runLoop_steps_le {α V : Type*} (f : α → V → α × ℕ) (c : V → ℕ)
    (hf : ∀ a v, (f a v).2 ≤ c v) (init : α) (l : List V) :
    (runLoop f init l).2 ≤ (l.map c).sum := by
  have h := foldl_steps_le f c hf l (init, 0)
  unfold runLoop
  simpa using h

/-- The closed neighbourhood of `v`. -/
noncomputable def cn {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset V :=
  insert v (G.neighborFinset v)

theorem sum_closed_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, (G.degree v + 1) ≤ 2 * G.edgeFinset.card + Fintype.card V :=
  calc ∑ v ∈ S, (G.degree v + 1) ≤ ∑ v : V, (G.degree v + 1) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    _ = 2 * G.edgeFinset.card + Fintype.card V := sum_degree_succ G

/-- A list that is a permutation of the vertices visits each vertex once. -/
theorem perm_sum {V : Type*} [DecidableEq V] [Fintype V] (l : List V)
    (h : l.Perm (Finset.univ : Finset V).toList) (f : V → ℕ) :
    (l.map f).sum = ∑ v, f v := by
  rw [(h.map f).sum_eq]
  exact Finset.sum_map_toList _ _

/-- One iteration of the deletion loop shared by `prune_redundant_vertices_dominating` and
`reverse_delete_dominating_set`: if `v` is still selected and every vertex of `N[v]` is dominated at
least twice, delete `v` and decrement the counts on `N[v]`. The iteration is charged `3 (deg v + 1)`
(the test of membership, the test of `N[v]` and the update of `N[v]`), or `1` when `v` is not
selected. -/
noncomputable def delStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Finset V × (V → ℕ)) (v : V) : (Finset V × (V → ℕ)) × ℕ :=
  if v ∈ st.1 then
    if ∀ u ∈ cn G v, 2 ≤ st.2 u then
      ((st.1.erase v, fun u => if u ∈ cn G v then st.2 u - 1 else st.2 u),
        3 * (G.degree v + 1))
    else (st, 3 * (G.degree v + 1))
  else (st, 1)

theorem delStep_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Finset V × (V → ℕ)) (v : V) :
    (delStep G a v).2 ≤ 3 * (G.degree v + 1) := by
  unfold delStep
  split_ifs <;> omega

/-- The number of vertices of `D` in `N[u]`: the table `dom_count` of the Python. -/
noncomputable def cntOf {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (u : V) : ℕ :=
  ((cn G u).filter (fun x => x ∈ D)).card

/-- The cost of filling the table: the closed neighbourhood of each vertex of `D` is read once. -/
noncomputable def countCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : ℕ :=
  ∑ v ∈ D, (G.degree v + 1)

/-- `prune_redundant_vertices_dominating`: the set after the deletions, and the steps. -/
noncomputable def prune {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : Finset V × ℕ :=
  ((runLoop (delStep G) (D, cntOf G D) D.toList).1.1,
    countCost G D + (runLoop (delStep G) (D, cntOf G D) D.toList).2)

/-- The pruning of a set takes at most `4 (n + 2m)` steps. -/
theorem prune_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    (prune G D).2 ≤ 4 * (2 * G.edgeFinset.card + Fintype.card V) := by
  have h1 := runLoop_steps_le (delStep G) (fun v => 3 * (G.degree v + 1)) (delStep_le G)
    (D, cntOf G D) D.toList
  have h2 : (D.toList.map (fun v => 3 * (G.degree v + 1))).sum =
      3 * ∑ v ∈ D, (G.degree v + 1) := by
    rw [Finset.sum_map_toList, Finset.mul_sum]
  have h3 := sum_closed_le G D
  unfold prune countCost
  dsimp only
  omega

/-- The four orders of `reverse_delete_dominating_set`. -/
inductive RDMode where
  | input
  | reverseInput
  | highDegree
  | lowDegree

/-- The order of each mode: the input order, its reverse, and the stable orders by decreasing and
by increasing degree (those of the bucket sorts of the Python). -/
noncomputable def rdOrder {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    RDMode → List V
  | .input => (Finset.univ : Finset V).toList
  | .reverseInput => (Finset.univ : Finset V).toList.reverse
  | .highDegree =>
    (Finset.univ : Finset V).toList.mergeSort (fun a b => decide (G.degree b ≤ G.degree a))
  | .lowDegree =>
    (Finset.univ : Finset V).toList.mergeSort (fun a b => decide (G.degree a ≤ G.degree b))

theorem rdOrder_perm {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (mode : RDMode) :
    (rdOrder G mode).Perm (Finset.univ : Finset V).toList := by
  cases mode
  · exact List.Perm.refl _
  · exact List.reverse_perm _
  · exact List.mergeSort_perm _ _
  · exact List.mergeSort_perm _ _

/-- The steps before the loop of `reverse_delete_dominating_set`: the order (`4 n`), the table of
counts (`n`), and its pass over the closed neighbourhoods. -/
noncomputable def rdSetupCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  4 * Fintype.card V + (Fintype.card V + ∑ v : V, (G.degree v + 1))

/-- `reverse_delete_dominating_set`: every vertex is selected and has `|N[u]|` selected vertices in
its closed neighbourhood; the loop deletes in the order of the mode. -/
noncomputable def reverseDelete {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (mode : RDMode) : Finset V × ℕ :=
  ((runLoop (delStep G) (Finset.univ, fun u => G.degree u + 1) (rdOrder G mode)).1.1,
    rdSetupCost G +
      (runLoop (delStep G) (Finset.univ, fun u => G.degree u + 1) (rdOrder G mode)).2)

/-- Every mode of `reverse_delete_dominating_set` takes at most `9 n + 8 m` steps. -/
theorem reverseDelete_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (mode : RDMode) :
    (reverseDelete G mode).2 ≤ 9 * Fintype.card V + 8 * G.edgeFinset.card := by
  have h1 := runLoop_steps_le (delStep G) (fun v => 3 * (G.degree v + 1)) (delStep_le G)
    (Finset.univ, fun u => G.degree u + 1) (rdOrder G mode)
  have h2 := perm_sum (rdOrder G mode) (rdOrder_perm G mode) (fun v => 3 * (G.degree v + 1))
  have h3 : ∑ v : V, 3 * (G.degree v + 1) = 3 * (2 * G.edgeFinset.card + Fintype.card V) := by
    rw [← Finset.mul_sum, sum_degree_succ]
  have h4 := sum_degree_succ G
  unfold reverseDelete rdSetupCost
  dsimp only
  omega

/-- The order of `greedy_closed_degree_dominating_set`: decreasing closed degree. -/
noncomputable def cdOrder {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V :=
  (Finset.univ : Finset V).toList.mergeSort (fun a b => decide (G.degree b ≤ G.degree a))

/-- One iteration of the sweep of `greedy_closed_degree_dominating_set`, with the state (the chosen
set, the dominated set): once every vertex is dominated the loop has returned (charged `1`);
otherwise `v` is chosen when `N[v]` has an undominated vertex, and `N[v]` is marked. -/
noncomputable def cdStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Finset V × Finset V) (v : V) : (Finset V × Finset V) × ℕ :=
  if st.2.card = Fintype.card V then (st, 1)
  else if ∀ u ∈ cn G v, u ∈ st.2 then (st, G.degree v + 1)
  else ((insert v st.1, st.2 ∪ cn G v), 2 * (G.degree v + 1))

theorem cdStep_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Finset V × Finset V) (v : V) :
    (cdStep G a v).2 ≤ 2 * (G.degree v + 1) := by
  unfold cdStep
  split_ifs <;> omega

/-- The sweep of `greedy_closed_degree_dominating_set`. -/
noncomputable def cdSweep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (Finset V × Finset V) × ℕ :=
  runLoop (cdStep G) ((∅ : Finset V), (∅ : Finset V)) (cdOrder G)

/-- `greedy_closed_degree_dominating_set`: the buckets (`4 n`), the sweep, and the pruning. -/
noncomputable def closedDegree {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V × ℕ :=
  ((prune G (cdSweep G).1.1).1,
    4 * Fintype.card V + (cdSweep G).2 + (prune G (cdSweep G).1.1).2)

theorem cdOrder_perm {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (cdOrder G).Perm (Finset.univ : Finset V).toList :=
  List.mergeSort_perm _ _

/-- `greedy_closed_degree_dominating_set` takes at most `10 n + 12 m` steps. -/
theorem closedDegree_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (closedDegree G).2 ≤ 10 * Fintype.card V + 12 * G.edgeFinset.card := by
  have h1 := runLoop_steps_le (cdStep G) (fun v => 2 * (G.degree v + 1)) (cdStep_le G)
    ((∅ : Finset V), (∅ : Finset V)) (cdOrder G)
  have h2 := perm_sum (cdOrder G) (cdOrder_perm G) (fun v => 2 * (G.degree v + 1))
  have h3 : ∑ v : V, 2 * (G.degree v + 1) = 2 * (2 * G.edgeFinset.card + Fintype.card V) := by
    rw [← Finset.mul_sum, sum_degree_succ]
  have h4 := prune_steps_le G (cdSweep G).1.1
  unfold closedDegree
  dsimp only
  unfold cdSweep at h4 ⊢
  omega

end Vega
