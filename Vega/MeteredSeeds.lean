module

public import Mathlib
public import Vega.MeteredSweeps
public import Vega.MeteredForest

@[expose] public section

/-!
# `four_seeds` as a metered program

`seed_and_complete_dominating_set` with `seed_limit = 4` takes the four vertices of largest closed
degree as seeds. For each seed it marks `N[seed]`, makes one pass over the vertices to find the one
of largest gain (the number of undominated vertices of its closed neighbourhood), adds it, makes up
to four more such passes, completes with the sweep of `cdStep` if the set does not yet dominate,
prunes, and tests the result; it returns at once for a set of at most two vertices, and otherwise
the smallest set.

A pass over the vertices reads the closed neighbourhood of each: it is charged `2 (deg v + 1)`
(the neighbourhood, and the test of membership). The residual passes of the Python stop at the first
pass that adds nothing; here the later passes are run and add nothing, which only adds steps. The
test `nx.is_dominating_set` is charged `4 n + 2 m`.
-/

namespace Vega

open Finset

/-- One iteration of a pass: the vertex of largest gain among those not in `D`, with its gain. -/
noncomputable def bestStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (dom D : Finset V) (st : ℕ × Option V) (v : V) : (ℕ × Option V) × ℕ :=
  (if v ∈ D then st
   else if st.2 = none ∨ st.1 < ((cn G v).filter (fun u => u ∉ dom)).card then
     (((cn G v).filter (fun u => u ∉ dom)).card, some v)
   else st,
   2 * (G.degree v + 1))

theorem bestStep_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (dom D : Finset V) (a : ℕ × Option V) (v : V) :
    (bestStep G dom D a v).2 ≤ 2 * (G.degree v + 1) := by
  unfold bestStep
  exact Nat.le_refl _

/-- A pass over the vertices. -/
noncomputable def bestPass {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (dom D : Finset V) : (ℕ × Option V) × ℕ :=
  runLoop (bestStep G dom D) (0, none) (Finset.univ : Finset V).toList

/-- A pass takes at most `2 (2 m + n)` steps. -/
theorem bestPass_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (dom D : Finset V) :
    (bestPass G dom D).2 ≤ 2 * (2 * G.edgeFinset.card + Fintype.card V) := by
  have h1 := runLoop_steps_le (bestStep G dom D) (fun v => 2 * (G.degree v + 1))
    (bestStep_le G dom D) (0, none) (Finset.univ : Finset V).toList
  have h2 := perm_sum (Finset.univ : Finset V).toList (List.Perm.refl _)
    (fun v => 2 * (G.degree v + 1))
  have h3 : ∑ v : V, 2 * (G.degree v + 1) = 2 * (2 * G.edgeFinset.card + Fintype.card V) := by
    rw [← Finset.mul_sum, sum_degree_succ]
  unfold bestPass
  omega

/-- The cost of marking the closed neighbourhood of the vertex found by a pass (none: nothing). -/
noncomputable def markCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Option V) : ℕ :=
  o.elim 0 (fun b => G.degree b + 1)

theorem markCost_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : Option V) : markCost G o ≤ Fintype.card V := by
  cases o with
  | none => simp [markCost]
  | some b =>
    have h := G.degree_lt_card_verts b
    show G.degree b + 1 ≤ Fintype.card V
    omega

/-- One residual pass: when some vertex is undominated, find the vertex of largest gain and add it
if its gain is positive. -/
noncomputable def residualStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Finset V × Finset V) (_u : Unit) : (Finset V × Finset V) × ℕ :=
  if st.2.card < Fintype.card V then
    if 0 < (bestPass G st.2 st.1).1.1 then
      ((bestPass G st.2 st.1).1.2.elim st (fun b => (insert b st.1, st.2 ∪ cn G b)),
        (bestPass G st.2 st.1).2 + markCost G (bestPass G st.2 st.1).1.2)
    else (st, (bestPass G st.2 st.1).2)
  else (st, 1)

theorem residualStep_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st : Finset V × Finset V) (u : Unit) :
    (residualStep G st u).2 ≤ 2 * (2 * G.edgeFinset.card + Fintype.card V) + Fintype.card V + 1 := by
  have h1 := bestPass_steps_le G st.2 st.1
  have h2 := markCost_le G (bestPass G st.2 st.1).1.2
  unfold residualStep
  split_ifs <;> omega

/-- The first selected seed and its marking: `{seed}` and `N[seed]`. -/
noncomputable def seedInit {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : Finset V × Finset V :=
  ({seed}, cn G seed)

/-- The pass that finds the second vertex of the seed, and the state after adding it. -/
noncomputable def seedPass {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : (ℕ × Option V) × ℕ :=
  bestPass G (seedInit G seed).2 (seedInit G seed).1

noncomputable def seedState1 {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : Finset V × Finset V :=
  if 0 < (seedPass G seed).1.1 then
    (seedPass G seed).1.2.elim (seedInit G seed)
      (fun b => (insert b (seedInit G seed).1, (seedInit G seed).2 ∪ cn G b))
  else seedInit G seed

/-- The four residual passes. -/
noncomputable def seedResid {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : (Finset V × Finset V) × ℕ :=
  runLoop (residualStep G) (seedState1 G seed) [(), (), (), ()]

/-- The completing sweep, when the set does not dominate; its outer loop over the closed degrees
costs `n`. -/
noncomputable def seedFall {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : (Finset V × Finset V) × ℕ :=
  if (seedResid G seed).1.2.card < Fintype.card V then
    runLoop (cdStep G) (seedResid G seed).1 (cdOrder G)
  else ((seedResid G seed).1, 0)

/-- The pruned set of a seed. -/
noncomputable def seedPruned {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : Finset V × ℕ :=
  prune G (seedFall G seed).1.1

/-- The steps of one seed: the marking of `N[seed]` (`n`), the pass for the second vertex, its
marking (`n`), the four residual passes, the outer loop of the sweep (`n`), the sweep, the pruning,
and the test of domination. -/
noncomputable def seedCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : ℕ :=
  Fintype.card V + (seedPass G seed).2 + markCost G (seedPass G seed).1.2 +
    (seedResid G seed).2 + Fintype.card V + (seedFall G seed).2 + (seedPruned G seed).2 +
    (4 * Fintype.card V + 2 * G.edgeFinset.card)

theorem seedResid_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (seed : V) :
    (seedResid G seed).2 ≤
      4 * (2 * (2 * G.edgeFinset.card + Fintype.card V) + Fintype.card V + 1) := by
  have h := runLoop_steps_le (residualStep G)
    (fun _ => 2 * (2 * G.edgeFinset.card + Fintype.card V) + Fintype.card V + 1)
    (residualStep_le G) (seedState1 G seed) [(), (), (), ()]
  unfold seedResid
  refine h.trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- The sweep takes at most `2 (2 m + n)` steps. -/
theorem seedFall_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (seed : V) :
    (seedFall G seed).2 ≤ 2 * (2 * G.edgeFinset.card + Fintype.card V) := by
  have h1 := runLoop_steps_le (cdStep G) (fun v => 2 * (G.degree v + 1)) (cdStep_le G)
    (seedResid G seed).1 (cdOrder G)
  have h2 := perm_sum (cdOrder G) (cdOrder_perm G) (fun v => 2 * (G.degree v + 1))
  have h3 : ∑ v : V, 2 * (G.degree v + 1) = 2 * (2 * G.edgeFinset.card + Fintype.card V) := by
    rw [← Finset.mul_sum, sum_degree_succ]
  unfold seedFall
  split_ifs
  · omega
  · dsimp only
    omega

/-- One seed takes at most `27 n + 34 m + 4` steps. -/
theorem seedCost_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (seed : V) :
    seedCost G seed ≤ 27 * Fintype.card V + 34 * G.edgeFinset.card + 4 := by
  have h1 := bestPass_steps_le G (seedInit G seed).2 (seedInit G seed).1
  have h2 := markCost_le G (seedPass G seed).1.2
  have h3 := seedResid_le G seed
  have h4 := seedFall_le G seed
  have h5 := prune_steps_le G (seedFall G seed).1.1
  unfold seedCost
  unfold seedPass at h2 ⊢
  unfold seedPruned
  omega

/-- The test of domination of the pruned set of a seed. -/
noncomputable def seedDominates {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) : Bool :=
  decide (∀ v : V, v ∈ D ∨ ∃ u ∈ D, G.Adj u v)

/-- One iteration of the loop over the seeds: the state is the smallest dominating set so far and
whether the function has returned (a set of at most two vertices). -/
noncomputable def seedsStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Option (Finset V) × Bool) (seed : V) : (Option (Finset V) × Bool) × ℕ :=
  if st.2 then (st, 1)
  else if seedDominates G (seedPruned G seed).1 then
    if (seedPruned G seed).1.card ≤ 2 then ((some (seedPruned G seed).1, true), seedCost G seed + 1)
    else
      ((match st.1 with
        | none => some (seedPruned G seed).1
        | some b => if (seedPruned G seed).1.card < b.card then some (seedPruned G seed).1 else some b,
        false), seedCost G seed + 1)
  else (st, seedCost G seed + 1)

theorem seedsStep_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st : Option (Finset V) × Bool) (seed : V) :
    (seedsStep G st seed).2 ≤ 27 * Fintype.card V + 34 * G.edgeFinset.card + 5 := by
  have h := seedCost_le G seed
  unfold seedsStep
  split_ifs <;> omega

/-- The seeds: the four vertices of largest closed degree. -/
noncomputable def fourSeedsList {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : List V :=
  (cdOrder G).take 4

/-- `seed_and_complete_dominating_set` with four seeds: the buckets (`4 n`) and the loop. -/
noncomputable def fourSeeds {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V × ℕ :=
  (((runLoop (seedsStep G) (none, false) (fourSeedsList G)).1.1).getD ∅,
    4 * Fintype.card V + (runLoop (seedsStep G) (none, false) (fourSeedsList G)).2)

/-- `four_seeds` takes at most `112 n + 136 m + 20` steps. -/
theorem fourSeeds_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (fourSeeds G).2 ≤ 112 * Fintype.card V + 136 * G.edgeFinset.card + 20 := by
  have h1 := runLoop_steps_le (seedsStep G)
    (fun _ => 27 * Fintype.card V + 34 * G.edgeFinset.card + 5) (seedsStep_le G)
    (none, false) (fourSeedsList G)
  have h2 : ((fourSeedsList G).map
      (fun _ => 27 * Fintype.card V + 34 * G.edgeFinset.card + 5)).sum ≤
      4 * (27 * Fintype.card V + 34 * G.edgeFinset.card + 5) := by
    have h := List.sum_le_length_nsmul
      ((fourSeedsList G).map (fun _ => 27 * Fintype.card V + 34 * G.edgeFinset.card + 5))
      (27 * Fintype.card V + 34 * G.edgeFinset.card + 5)
      (by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨a, _, rfl⟩ := hx
        exact Nat.le_refl _)
    have hl : (fourSeedsList G).length ≤ 4 := by
      unfold fourSeedsList
      simp
    rw [List.length_map, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ hl)
  unfold fourSeeds
  dsimp only
  omega

end Vega
