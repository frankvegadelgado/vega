module

public import Mathlib
public import Vega.Metered

@[expose] public section

/-!
# The score sweeps as metered programs

`low_degree_witness_dominating_set`, `medium_degree_witness_dominating_set` and
`order_ownership_witness_dominating_set` (both modes) share the shape of
`greedy_closed_degree_dominating_set` (`Vega.Metered`): a score of every vertex, the vertices in
buckets of decreasing score (a stable order), the coverage sweep of `cdStep`, and the pruning. Only
the score and the cost of computing it differ. The meter and the primitives are those of
`Vega.Metered`; the cost of computing a score is the cost of the loop of the Python that fills it.
-/

namespace Vega

open Finset

/-- The vertices by decreasing score, ties in input order (the buckets of the Python). -/
noncomputable def sweepOrder {V : Type*} [DecidableEq V] [Fintype V] (score : V → ℕ) : List V :=
  (Finset.univ : Finset V).toList.mergeSort (fun a b => decide (score b ≤ score a))

theorem sweepOrder_perm {V : Type*} [DecidableEq V] [Fintype V] (score : V → ℕ) :
    (sweepOrder score).Perm (Finset.univ : Finset V).toList :=
  List.mergeSort_perm _ _

/-- The coverage sweep over the order of the scores. -/
noncomputable def sweepRun {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (score : V → ℕ) : (Finset V × Finset V) × ℕ :=
  runLoop (cdStep G) ((∅ : Finset V), (∅ : Finset V)) (sweepOrder score)

/-- The shape of the four strategies: the steps of computing the scores (`setup`), the buckets
(`4 n`), the sweep, and the pruning. -/
noncomputable def scoreSweep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (score : V → ℕ) (setup : ℕ) : Finset V × ℕ :=
  ((prune G (sweepRun G score).1.1).1,
    setup + 4 * Fintype.card V + (sweepRun G score).2 + (prune G (sweepRun G score).1.1).2)

/-- A score sweep takes at most `setup + 10 n + 12 m` steps, for every score. -/
theorem scoreSweep_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (score : V → ℕ) (setup : ℕ) :
    (scoreSweep G score setup).2 ≤ setup + 10 * Fintype.card V + 12 * G.edgeFinset.card := by
  have h1 := runLoop_steps_le (cdStep G) (fun v => 2 * (G.degree v + 1)) (cdStep_le G)
    ((∅ : Finset V), (∅ : Finset V)) (sweepOrder score)
  have h2 := perm_sum (sweepOrder score) (sweepOrder_perm score) (fun v => 2 * (G.degree v + 1))
  have h3 : ∑ v : V, 2 * (G.degree v + 1) = 2 * (2 * G.edgeFinset.card + Fintype.card V) := by
    rw [← Finset.mul_sum, sum_degree_succ]
  have h4 := prune_steps_le G (sweepRun G score).1.1
  unfold scoreSweep
  dsimp only
  unfold sweepRun at h4 ⊢
  omega

/-- The steps of the loop over the witnesses (the vertices of degree at most `thr`): the closed
neighbourhood of each. -/
noncomputable def witLoop {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (thr : ℕ) : ℕ :=
  ∑ w ∈ (Finset.univ : Finset V).filter (fun w => G.degree w ≤ thr), (G.degree w + 1)

theorem witLoop_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (thr : ℕ) :
    witLoop G thr ≤ 2 * G.edgeFinset.card + Fintype.card V :=
  sum_closed_le G _

/-- The score of `v` for the witnesses of degree at most `thr`: one if `v` is a witness, plus one
for each witness among its neighbours. -/
noncomputable def witScore {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (thr : ℕ) (v : V) : ℕ :=
  (if G.degree v ≤ thr then 1 else 0) +
    ((G.neighborFinset v).filter (fun w => G.degree w ≤ thr)).card

/-- `low_degree_witness_dominating_set`: the witnesses have degree at most two. The setup is the
degrees, the set of witnesses and the table of scores (`3 n`), and the loop over the witnesses. -/
noncomputable def lowDegreeWitness {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V × ℕ :=
  scoreSweep G (witScore G 2) (3 * Fintype.card V + witLoop G 2)

theorem lowDegreeWitness_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (lowDegreeWitness G).2 ≤ 14 * Fintype.card V + 14 * G.edgeFinset.card := by
  have h1 := scoreSweep_steps_le G (witScore G 2) (3 * Fintype.card V + witLoop G 2)
  have h2 := witLoop_le G 2
  unfold lowDegreeWitness
  omega

/-- The threshold of the medium-degree and ownership strategies: the average degree, at least two. -/
noncomputable def avgThreshold {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  max 2 ((2 * G.edgeFinset.card) / max 1 (Fintype.card V))

/-- `medium_degree_witness_dominating_set`: the setup is the average degree, the degrees, the
witnesses, the table of scores and its maximum (`6 n`), and the loop over the witnesses; with no
witness the function returns the empty set after the setup. -/
noncomputable def mediumDegreeWitness {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V × ℕ :=
  if ((Finset.univ : Finset V).filter (fun w => G.degree w ≤ avgThreshold G)).Nonempty then
    scoreSweep G (witScore G (avgThreshold G)) (6 * Fintype.card V + witLoop G (avgThreshold G))
  else (∅, 6 * Fintype.card V + witLoop G (avgThreshold G))

theorem mediumDegreeWitness_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (mediumDegreeWitness G).2 ≤ 17 * Fintype.card V + 14 * G.edgeFinset.card := by
  have h1 := scoreSweep_steps_le G (witScore G (avgThreshold G))
    (6 * Fintype.card V + witLoop G (avgThreshold G))
  have h2 := witLoop_le G (avgThreshold G)
  unfold mediumDegreeWitness
  split_ifs
  · omega
  · dsimp only
    omega

/-- The two ownership orders of `order_ownership_witness_dominating_set`. -/
inductive OwnerMode where
  | late
  | early

/-- The owner of the witness `w`: among the vertices of `N[w]` of degree above the threshold, the
one of the latest (or earliest) position; none when there is no such vertex. -/
noncomputable def ownerOf {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (thr : ℕ) (pos : V → ℕ) : OwnerMode → V → Option V
  | .late, w =>
    if h : ((cn G w).filter (fun v => thr < G.degree v)).Nonempty then
      some (Classical.choose (Finset.exists_max_image _ pos h))
    else none
  | .early, w =>
    if h : ((cn G w).filter (fun v => thr < G.degree v)).Nonempty then
      some (Classical.choose (Finset.exists_min_image _ pos h))
    else none

/-- The score of `v`: the number of witnesses that it owns. -/
noncomputable def ownerScore {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (thr : ℕ) (pos : V → ℕ) (mode : OwnerMode) (v : V) : ℕ :=
  ((Finset.univ : Finset V).filter
    (fun w => G.degree w ≤ thr ∧ ownerOf G thr pos mode w = some v)).card

/-- `order_ownership_witness_dominating_set`, for any numbering `pos` of the vertices (the position
in the input order): the setup is the list of vertices, the positions, the degrees, the threshold,
the table of scores and its maximum (`6 n`), the test of every vertex (`n`), and the closed
neighbourhood of each witness. -/
noncomputable def ownerWitness {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → ℕ) (mode : OwnerMode) : Finset V × ℕ :=
  scoreSweep G (ownerScore G (avgThreshold G) pos mode)
    (7 * Fintype.card V + witLoop G (avgThreshold G))

theorem ownerWitness_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → ℕ) (mode : OwnerMode) :
    (ownerWitness G pos mode).2 ≤ 18 * Fintype.card V + 14 * G.edgeFinset.card := by
  have h1 := scoreSweep_steps_le G (ownerScore G (avgThreshold G) pos mode)
    (7 * Fintype.card V + witLoop G (avgThreshold G))
  have h2 := witLoop_le G (avgThreshold G)
  unfold ownerWitness
  omega

end Vega
