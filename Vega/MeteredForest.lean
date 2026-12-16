module

public import Mathlib
public import Vega.MeteredBfs
public import Vega.MeteredBaker

@[expose] public section

/-!
# `spanning_forest_dp` as a metered program

`spanning_tree_dominating_set` builds the forest `T` (`degree_first_spanning_forest`, written in
`Vega.MeteredBfs`), solves the minimum dominating set of `T` by a dynamic program, finds the
connected components of `G`, and prunes the solution in each component, dropping low-degree vertices
first.

The dynamic program (`tree_minimum_dominating_set`) is a breadth-first search of `T`, then loops over
the vertices of the search order, each reading the children of the vertex once (so `n - 1` entries in
all): the search is written (`bfsAll`), and the loops are charged `6 n` in all (the table of
children, its filling, the pass that computes the three states of each vertex, and the pass that
reconstructs the set, each reading every vertex and every child once). The forest is a parameter
`T ≤ G` (a graph on the same vertices whose edges are edges of `G`), and so is the set `S` that the
dynamic program returns: the bound holds for all of them.
-/

namespace Vega

open Finset

/-- `tree_minimum_dominating_set` on the forest `T`: a breadth-first search from every vertex, and
`6 n` for the loops over the order. -/
noncomputable def treeDpSteps {V : Type*} [DecidableEq V] [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] : ℕ :=
  (bfsAll T (fun (_ : Unit) _ _ _ => ()) () (Finset.univ : Finset V).toList).2 +
    6 * Fintype.card V

/-- The dynamic program on a forest `T` whose edges are edges of `G` takes at most `8 n + 2 m`
steps. -/
theorem treeDpSteps_le {V : Type*} [DecidableEq V] [Fintype V] (G T : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hT : T ≤ G) :
    treeDpSteps T ≤ 8 * Fintype.card V + 2 * G.edgeFinset.card := by
  have h := bfsAll_steps_le T (fun (_ : Unit) _ _ _ => ()) ()
    (Finset.univ : Finset V).toList (by simp)
  have h2 : T.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hT)
  unfold treeDpSteps
  omega

/-- The order of the pruning of `_prune_low_degree_first`: the chosen vertices by increasing degree. -/
noncomputable def lowOrder {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : List V :=
  D.toList.mergeSort (fun a b => decide (G.degree a ≤ G.degree b))

theorem lowOrder_sum {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (f : V → ℕ) :
    ((lowOrder G D).map f).sum = ∑ v ∈ D, f v := by
  have h := (List.mergeSort_perm D.toList (fun a b => decide (G.degree a ≤ G.degree b))).map f
  unfold lowOrder
  rw [h.sum_eq]
  exact Finset.sum_map_toList _ _

/-- `_prune_low_degree_first`: the pruning loop in the order of increasing degree. The buckets (up to
the maximum degree of `D`, at most `n`) and their filling (`|D| ≤ n`) are charged `2 n`. -/
noncomputable def pruneLow {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : Finset V × ℕ :=
  ((runLoop (delStep G) (D, cntOf G D) (lowOrder G D)).1.1,
    countCost G D + 2 * Fintype.card V +
      (runLoop (delStep G) (D, cntOf G D) (lowOrder G D)).2)

/-- The pruning takes at most `8 m + 6 n` steps. -/
theorem pruneLow_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    (pruneLow G D).2 ≤ 8 * G.edgeFinset.card + 6 * Fintype.card V := by
  have h1 := runLoop_steps_le (delStep G) (fun v => 3 * (G.degree v + 1)) (delStep_le G)
    (D, cntOf G D) (lowOrder G D)
  have h2 := lowOrder_sum G D (fun v => 3 * (G.degree v + 1))
  have h3 : ∑ v ∈ D, 3 * (G.degree v + 1) = 3 * ∑ v ∈ D, (G.degree v + 1) := by
    rw [Finset.mul_sum]
  have h4 := sum_closed_le G D
  unfold pruneLow countCost
  dsimp only
  omega

/-- The steps of `spanning_tree_dominating_set`: the forest, the dynamic program on it, the
components of `G` (a traversal), the intersection of the solution with each component and the
subgraph of the component (`3 n`), and the pruning. -/
noncomputable def spanningForestSteps {V : Type*} [DecidableEq V] [Fintype V] (G T : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel T.Adj] (S : Finset V) : ℕ :=
  (degreeFirstForest G).2 + treeDpSteps T +
    (bfsAll G (fun (_ : Unit) _ _ _ => ()) () (Finset.univ : Finset V).toList).2 +
    3 * Fintype.card V + (pruneLow G S).2

/-- `spanning_forest_dp` takes at most `27 n + 14 m` steps, whatever the forest `T ≤ G` and the set
`S` returned by the dynamic program. -/
theorem spanningForestSteps_le {V : Type*} [DecidableEq V] [Fintype V] (G T : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hT : T ≤ G) (S : Finset V) :
    spanningForestSteps G T S ≤ 27 * Fintype.card V + 14 * G.edgeFinset.card := by
  have h1 := degreeFirstForest_steps_le G
  have h2 := treeDpSteps_le G T hT
  have h3 := bfsAll_steps_le G (fun (_ : Unit) _ _ _ => ()) ()
    (Finset.univ : Finset V).toList (by simp)
  have h4 := pruneLow_steps_le G S
  unfold spanningForestSteps
  omega

/-- The edges of `degree_first_spanning_forest` are edges of `G`: a property of the state that the
search carries, kept by every update made for an adjacent pair, holds at the end of the traversal. -/
theorem foldl_inv {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : β → Prop) (edge : β → V → V → Bool → β)
    (hedge : ∀ b x y new, G.Adj x y → P b → P (edge b x y new)) (x : V) (seen : Finset V) :
    ∀ (l : List V), (∀ y ∈ l, G.Adj x y) → ∀ b, P b →
      P (l.foldl (fun b y => edge b x y (decide (y ∉ seen))) b) := by
  intro l
  induction l with
  | nil => intro _ b hb; exact hb
  | cons y l ih =>
    intro hl b hb
    simp only [List.foldl_cons]
    exact ih (fun z hz => hl z (by simp [hz])) _
      (hedge b x y _ (hl y (by simp)) hb)

theorem bfsNext_inv {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : β → Prop) (edge : β → V → V → Bool → β)
    (hedge : ∀ b x y new, G.Adj x y → P b → P (edge b x y new)) (seen : Finset V) (x : V)
    (q : List V) (b : β) (hb : P b) : P (bfsNext G edge seen x q b).2.2 := by
  unfold bfsNext
  dsimp only
  exact foldl_inv G P edge hedge x seen _ (fun y hy => by
    have h := Finset.mem_toList.1 hy
    simpa using h) b hb

theorem bfsRun_inv {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : β → Prop) (edge : β → V → V → Bool → β)
    (hedge : ∀ b x y new, G.Adj x y → P b → P (edge b x y new)) :
    ∀ (k : ℕ) (s : Finset V × List V × β), P s.2.2 → P (bfsRun G edge k s).1.2.2 := by
  intro k
  induction k with
  | zero => intro s hs; simpa [bfsRun] using hs
  | succ k ih =>
    rintro ⟨seen, q, b⟩ hs
    cases q with
    | nil => simpa [bfsRun] using hs
    | cons x q =>
      simp only [bfsRun]
      exact ih _ (bfsNext_inv G P edge hedge seen x q b hs)

theorem bfsStep_inv {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : β → Prop) (edge : β → V → V → Bool → β)
    (hedge : ∀ b x y new, G.Adj x y → P b → P (edge b x y new)) (st : Finset V × β) (root : V)
    (h : P st.2) : P (bfsStep G edge st root).1.2 := by
  unfold bfsStep
  split_ifs with hr
  · exact h
  · exact bfsRun_inv G P edge hedge (Fintype.card V) (insert root st.1, [root], st.2) h

theorem bfsAll_inv {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : β → Prop) (edge : β → V → V → Bool → β)
    (hedge : ∀ b x y new, G.Adj x y → P b → P (edge b x y new)) (b0 : β) (hb0 : P b0)
    (roots : List V) : P (bfsAll G edge b0 roots).1.2 := by
  have key : ∀ (l : List V) (p : (Finset V × β) × ℕ), P p.1.2 →
      P (l.foldl (fun q v => ((bfsStep G edge q.1 v).1, q.2 + (bfsStep G edge q.1 v).2)) p).1.2 := by
    intro l
    induction l with
    | nil => intro p hp; exact hp
    | cons v l ih =>
      intro p hp
      simp only [List.foldl_cons]
      exact ih _ (bfsStep_inv G P edge hedge p.1 v hp)
  unfold bfsAll runLoop
  exact key roots _ hb0

/-- Every edge of the forest of `degree_first_spanning_forest` is an edge of `G`. -/
theorem degreeFirstForest_edges {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∀ e ∈ (degreeFirstForest G).1, e ∈ G.edgeSet := by
  have h := bfsAll_inv G (fun t : Finset (Sym2 V) => ∀ e ∈ t, e ∈ G.edgeSet)
    (fun (t : Finset (Sym2 V)) x y new => if new then insert s(x, y) t else t)
    (by
      intro b x y new hxy hb e he
      split_ifs at he with hn
      · rcases Finset.mem_insert.1 he with rfl | he'
        · simpa using hxy
        · exact hb e he'
      · exact hb e he)
    (∅ : Finset (Sym2 V)) (by intro e he; simp at he)
    (sweepOrder (fun v => G.degree v))
  exact h

/-- The forest of `degree_first_spanning_forest` as a graph on `V`. -/
noncomputable def forestGraph {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∈ (degreeFirstForest G).1}

/-- The forest is a subgraph of `G`. -/
theorem forestGraph_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : forestGraph G ≤ G := by
  intro a b hab
  unfold forestGraph at hab
  rw [SimpleGraph.fromEdgeSet_adj] at hab
  have h := degreeFirstForest_edges G _ (show s(a, b) ∈ (degreeFirstForest G).1 from hab.1)
  simpa using h

/-- `spanning_forest_dp` on the forest that `degree_first_spanning_forest` builds takes at most
`27 n + 14 m` steps, whatever the set `S` returned by the dynamic program. -/
theorem spanningForest_forest_steps_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (forestGraph G).Adj] (S : Finset V) :
    spanningForestSteps G (forestGraph G) S ≤ 27 * Fintype.card V + 14 * G.edgeFinset.card :=
  spanningForestSteps_le G (forestGraph G) (forestGraph_le G) S

end Vega
