module

public import Mathlib
public import Vega.StrategySteps
public import Vega.C0
public import Vega.PySteps
public import Vega.SwapSteps

@[expose] public section

/-!
# The operations of every strategy of Furones

`Vega.StrategySteps` proves that a strategy that is a list of operations, each a pass over the
vertices or a scan of adjacency lists, takes at most `|ops| (n + 2m)` steps. This module writes the
list of operations of each strategy of the pipeline of `furones/polynomial.py`, in the order of the
pipeline, with a comment that names the pass of the code that each operation stands for, and proves
the bound of each (`*_steps_le`) and of the whole pipeline (`furones_steps_linear`):

| strategy | operations | code |
|---|---|---|
| `c0`, `c0_guided` | `(s + 4)(4n + 8m)` | `almost_tree.py`, `Vega.PySteps` |
| `reverse_delete_*` (4 modes) | 5 | `reverse_delete_dominating_set` |
| `closed_degree` | 6 | `greedy_closed_degree_dominating_set` |
| `max_coverage` | 8 | `greedy_max_coverage_dominating_set` |
| `low_degree_witness` | 9 | `low_degree_witness_dominating_set` |
| `medium_degree_witness` | 10 | `medium_degree_witness_dominating_set` |
| `owner_late`, `owner_early` | 11 | `order_ownership_witness_dominating_set` |
| `spanning_forest_dp` | 14 | `spanning_tree_dominating_set` |
| `baker_tscc` | 19 | `lifted_tscc_baker_dominating_set` |
| `bipartite_double_cover` | 3 | `max_cut_bipartite` |
| `four_seeds` | 53 | `seed_and_complete_dominating_set` |
| `auxiliary_fixed_layers` | 9 on `G`, 26 on the auxiliary graph | `salvador_planar_bipartite_baker_candidate` |
| `union_reprune` | 12 | `improve.union_reprune` |
| `bounded_swap_*` | `callWork`, `Vega.SwapSteps` | `weighted_search.py` |

The candidate of a strategy is validated and pruned by `record` (`recordOps`).

The lists of operations are read from the code: each scan of `Finset.univ` stands for a loop over
all vertices that reads the closed neighbourhood of each, and each scan of the chosen set `D` for a
loop over the chosen vertices. The counters of `furones/steps.py` and the work counters of
`union_reprune` and of the swap search measure the same quantities on the implementation, and
`car/car_portfolio_steps.py` checks that they do not exceed the bounds of this module. Every
strategy is linear in the strict sense: `spanning_forest_dp` builds its forest by breadth-first
search from the vertices of highest degree and uses no union-find structure.

The sizes of the sets of choices of `c0`, the size of the auxiliary graph of
`auxiliary_fixed_layers` and the work of the swap searches are not assumed: they are computed from
the definitions `guidedFamily` (`Vega.C0`), `auxNodes`, `auxEdges` (below) and `callWork`
(`Vega.SwapSteps`), and `furones_steps_linear` quantifies over all graphs and all states.
-/

namespace Vega

open Finset

/-- A pass that reads the closed neighbourhood of every vertex. -/
def scanAll (V : Type*) [Fintype V] : Op V := Op.scan Finset.univ

/-- `prune_redundant_vertices_dominating` on the set `D`: the dominator counts, the test of each
vertex of `D` and the update after a removal are three scans of the closed neighbourhoods of `D`. -/
def pruneOps {V : Type*} (D : Finset V) : List (Op V) := [Op.scan D, Op.scan D, Op.scan D]

/-- `record` of `polynomial.py`: the test that `D` dominates, its pruning, and the second test. -/
def recordOps {V : Type*} (D : Finset V) : List (Op V) :=
  [Op.scan D, Op.vertices] ++ pruneOps D ++ [Op.scan D, Op.vertices]

/-- `reverse_delete_dominating_set`: the list of vertices, the degree buckets, the dominator counts,
the test of each vertex and the update after a removal. -/
def reverseDeleteOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, scanAll V, scanAll V, Op.scan D]

/-- `greedy_closed_degree_dominating_set`: the degree buckets, the test of each vertex in the
sweep, the marking of the chosen vertices, and the pruning. -/
def closedDegreeOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, scanAll V, Op.scan D] ++ pruneOps D

/-- `greedy_max_coverage_dominating_set`: the gains, the buckets, the set of undominated vertices,
the closed neighbourhoods of the chosen vertices, one scan of the closed neighbourhood of every
vertex when it is first dominated (the decrements of the gains), and the pruning. -/
def maxCoverageOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, Op.vertices, Op.scan D, scanAll V] ++ pruneOps D

/-- `low_degree_witness_dominating_set`: the degrees, the low-degree witnesses, their scores, the
buckets, the sweep, the marking of the chosen vertices, and the pruning. -/
def lowDegreeWitnessOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, scanAll V, Op.vertices, scanAll V, Op.scan D] ++ pruneOps D

/-- `medium_degree_witness_dominating_set`: as the low-degree version, with the average degree and
the maximum score. -/
def mediumDegreeWitnessOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, scanAll V, Op.vertices, Op.vertices, scanAll V, Op.scan D] ++
    pruneOps D

/-- `order_ownership_witness_dominating_set`: the positions, the degrees, the owner of each
witness, the maximum score, the buckets, the sweep, the marking, and the pruning. -/
def ownerOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, Op.vertices, scanAll V, Op.vertices, Op.vertices, scanAll V,
    Op.scan D] ++ pruneOps D

/-- `spanning_tree_dominating_set`: the degrees, the buckets of the vertices, the breadth-first
search of the forest (the closed neighbourhoods and the marks), the vertices of the forest, the
breadth-first order of the tree dynamic program and its three passes over the vertices, the
connected components, the subgraph of each component, and `_prune_low_degree_first`. -/
def spanningForestOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, scanAll V, Op.vertices, scanAll V, Op.vertices, Op.vertices,
    Op.vertices, scanAll V, scanAll V, Op.vertices, Op.scan D, Op.scan D, Op.scan D]

/-- `lifted_tscc_baker_dominating_set`: the copy of the graph, the isolated vertices, the copy of
the cascade, four passes of the pendant and isolated cascade, the construction of the Baker graph,
the breadth-first layers, the separators, the greedy cover of the separators (two passes), the
minimisation (three passes), the lift, and the pruning. -/
def bakerOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [scanAll V, Op.vertices, scanAll V, scanAll V, scanAll V, scanAll V, scanAll V, scanAll V,
    scanAll V, Op.vertices, scanAll V, scanAll V, scanAll V, scanAll V, scanAll V,
    Op.scan D, Op.scan D, Op.scan D, Op.vertices]

/-- `max_cut_bipartite`: the weights, the breadth-first search of every component, and the
choice of the cheaper side. -/
def bipartiteOps {V : Type*} [Fintype V] : List (Op V) := [Op.vertices, scanAll V, Op.vertices]

/-- One seed of `seed_and_complete_dominating_set`: the closed neighbourhood of the seed, the
choice of the second vertex, four residual passes, the completing sweep, the pruning, and the test
(thirteen operations, two of them spare). -/
def seedOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.scan D, scanAll V, scanAll V, scanAll V, scanAll V, scanAll V, scanAll V, scanAll V,
    scanAll V, Op.scan D, Op.scan D, Op.scan D, Op.scan D]

/-- `seed_and_complete_dominating_set` with `seed_limit = 4`: the degree buckets and four seeds. -/
def fourSeedsOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices] ++ seedOps D ++ seedOps D ++ seedOps D ++ seedOps D

/-- The part of `salvador_planar_bipartite_baker_candidate` that reads the graph `G`: the copy,
the degrees, the construction of the auxiliary graph, the decoding, the vertices left undominated,
and the pruning. -/
def auxiliaryOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [scanAll V, scanAll V, scanAll V, Op.vertices, scanAll V, Op.vertices] ++ pruneOps D

/-- The neighbours of `u` that remain when `u` is processed by
`_build_salvador_planar_bipartite_auxiliary`: those that come later in the order `pos` of its loop. -/
def auxRem {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → ℕ) (u : V) : Finset V :=
  (G.neighborFinset u).filter (fun v => pos u < pos v)

/-- The incidences of the auxiliary graph: each processed edge `{u, v}` makes the incidence nodes
`x_uv` and `x_vu`. -/
def auxRemTotal {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → ℕ) : ℕ :=
  ∑ u, (auxRem G pos u).card

/-- The nodes of the auxiliary graph `B`: two for each processed edge. -/
def auxNodes {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → ℕ) : ℕ :=
  2 * auxRemTotal G pos

/-- The cyclic consistency edges of a vertex with `k` remaining neighbours: `k - 1` between
consecutive incidences, and one that closes the cycle when `k > 1`. -/
def consEdges (k : ℕ) : ℕ := if 1 < k then k else 0

/-- The edges of `B`: for each vertex, one forcing edge `{x_uv, x_vu}` for each remaining neighbour
and its consistency edges. -/
def auxEdges {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → ℕ) : ℕ :=
  ∑ u, ((auxRem G pos u).card + consEdges (auxRem G pos u).card)

theorem consEdges_le (k : ℕ) : consEdges k ≤ k := by
  unfold consEdges
  split_ifs <;> omega

/-- The processed edges are at most the adjacency entries: `∑ |rem u| ≤ ∑ deg u = 2m`. -/
theorem auxRemTotal_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → ℕ) : auxRemTotal G pos ≤ 2 * G.edgeFinset.card := by
  unfold auxRemTotal auxRem
  rw [← G.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_le_sum (fun u _ => ?_)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

theorem auxEdges_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → ℕ) : auxEdges G pos ≤ 2 * auxRemTotal G pos := by
  calc auxEdges G pos ≤ ∑ u, 2 * (auxRem G pos u).card :=
        Finset.sum_le_sum (fun u _ => by
          have := consEdges_le (auxRem G pos u).card
          omega)
    _ = 2 * auxRemTotal G pos := by
        unfold auxRemTotal
        rw [Finset.mul_sum]

/-- The steps of the `26` operations of `salvador_planar_bipartite_baker_candidate` on `B` (its
connected components, its breadth-first layers, and for each of the three candidates the sweep, the
repair, three prunings and the test): each reads at most the nodes and the adjacency entries of `B`. -/
def auxGraphSteps {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → ℕ) : ℕ :=
  26 * (auxNodes G pos + 2 * auxEdges G pos)

/-- The graph `B` has at most `4m` nodes and `4m` edges, so its `26` operations take at most `312 m`
steps, whatever the order in which the vertices are processed. -/
theorem auxGraphSteps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → ℕ) : auxGraphSteps G pos ≤ 312 * G.edgeFinset.card := by
  have h1 := auxRemTotal_le G pos
  have h2 := auxEdges_le G pos
  unfold auxGraphSteps auxNodes
  omega

/-- `improve.union_reprune`: the votes, the completion (the chosen vertices, the buckets, the
decrements, the sweep) and the pruning (the counts, the buckets, the test and the update). -/
def unionRepruneOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, Op.vertices, Op.scan D, Op.vertices, scanAll V, Op.scan D,
    Op.vertices, Op.scan D, Op.vertices, Op.scan D, Op.scan D]

/-- Add the validation and the pruning of `record`. -/
def withRecord {V : Type*} (ops : List (Op V)) (D : Finset V) : List (Op V) := ops ++ recordOps D

/-- The operations of all the strategies of the pipeline that are lists of operations on `G`
(`c0`, `c0_guided` and the swap searches are bounded separately), each with its `record`. -/
def pipelineOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  withRecord (reverseDeleteOps D) D ++ withRecord (reverseDeleteOps D) D ++
  withRecord (reverseDeleteOps D) D ++ withRecord (reverseDeleteOps D) D ++
  withRecord (closedDegreeOps D) D ++ withRecord (maxCoverageOps D) D ++
  withRecord (lowDegreeWitnessOps D) D ++ withRecord (mediumDegreeWitnessOps D) D ++
  withRecord (ownerOps D) D ++ withRecord (ownerOps D) D ++
  withRecord (spanningForestOps D) D ++ withRecord (bakerOps D) D ++
  withRecord bipartiteOps D ++ withRecord (fourSeedsOps D) D ++
  withRecord (auxiliaryOps D) D ++ withRecord (unionRepruneOps D) D ++
  recordOps D ++ recordOps D ++ recordOps D ++ recordOps D

theorem opsSteps_le_of_length {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ops : List (Op V)) (k : ℕ) (h : ops.length ≤ k) :
    opsSteps G ops ≤ k * (Fintype.card V + 2 * G.edgeFinset.card) :=
  (opsSteps_le G ops).trans (Nat.mul_le_mul_right _ h)

theorem reverseDeleteOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (reverseDeleteOps D) ≤ 5 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 5 (by simp [reverseDeleteOps])

theorem closedDegreeOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (closedDegreeOps D) ≤ 6 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 6 (by simp [closedDegreeOps, pruneOps])

theorem maxCoverageOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (maxCoverageOps D) ≤ 8 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 8 (by simp [maxCoverageOps, pruneOps])

theorem lowDegreeWitnessOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (lowDegreeWitnessOps D) ≤ 9 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 9 (by simp [lowDegreeWitnessOps, pruneOps])

theorem mediumDegreeWitnessOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (mediumDegreeWitnessOps D) ≤ 10 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 10 (by simp [mediumDegreeWitnessOps, pruneOps])

theorem owner_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (ownerOps D) ≤ 11 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 11 (by simp [ownerOps, pruneOps])

theorem spanningForest_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (spanningForestOps D) ≤ 14 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 14 (by simp [spanningForestOps])

theorem baker_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (bakerOps D) ≤ 19 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 19 (by simp [bakerOps])

theorem bipartite_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    opsSteps G (bipartiteOps (V := V)) ≤ 3 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 3 (by simp [bipartiteOps])

theorem fourSeedsOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (fourSeedsOps D) ≤ 53 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 53 (by simp [fourSeedsOps, seedOps])

theorem auxiliary_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (auxiliaryOps D) ≤ 9 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 9 (by simp [auxiliaryOps, pruneOps])

theorem unionRepruneOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (unionRepruneOps D) ≤ 12 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 12 (by simp [unionRepruneOps])

/-- The validation and the pruning of a candidate take at most `8 (n + 2m)` steps. -/
theorem record_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (recordOps D) ≤ 8 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 8 (by simp [recordOps, pruneOps])

theorem recordOps_length {V : Type*} (D : Finset V) : (recordOps D).length = 7 := by
  simp [recordOps, pruneOps]

theorem withRecord_length {V : Type*} (ops : List (Op V)) (D : Finset V) :
    (withRecord ops D).length = ops.length + 7 := by
  simp [withRecord, recordOps_length]

theorem reverseDeleteOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (reverseDeleteOps D).length = 5 := by simp [reverseDeleteOps]

theorem closedDegreeOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (closedDegreeOps D).length = 6 := by simp [closedDegreeOps, pruneOps]

theorem maxCoverageOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (maxCoverageOps D).length = 8 := by simp [maxCoverageOps, pruneOps]

theorem lowDegreeWitnessOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (lowDegreeWitnessOps D).length = 9 := by simp [lowDegreeWitnessOps, pruneOps]

theorem mediumDegreeWitnessOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (mediumDegreeWitnessOps D).length = 10 := by simp [mediumDegreeWitnessOps, pruneOps]

theorem ownerOps_length {V : Type*} [Fintype V] (D : Finset V) : (ownerOps D).length = 11 := by
  simp [ownerOps, pruneOps]

theorem spanningForestOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (spanningForestOps D).length = 14 := by simp [spanningForestOps]

theorem bakerOps_length {V : Type*} [Fintype V] (D : Finset V) : (bakerOps D).length = 19 := by
  simp [bakerOps]

theorem bipartiteOps_length {V : Type*} [Fintype V] : (bipartiteOps (V := V)).length = 3 := by
  simp [bipartiteOps]

theorem seedOps_length {V : Type*} [Fintype V] (D : Finset V) : (seedOps D).length = 13 := by
  simp [seedOps]

theorem fourSeedsOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (fourSeedsOps D).length = 53 := by
  simp [fourSeedsOps, seedOps_length]

theorem auxiliaryOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (auxiliaryOps D).length = 9 := by simp [auxiliaryOps, pruneOps]

theorem unionRepruneOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (unionRepruneOps D).length = 12 := by simp [unionRepruneOps]

/-- The list of operations of the whole pipeline has at most `400` operations (it has `325`). -/
theorem pipelineOps_length_le {V : Type*} [Fintype V] (D : Finset V) :
    (pipelineOps D).length ≤ 400 := by
  have a1 := withRecord_length (reverseDeleteOps D) D
  have a2 := withRecord_length (closedDegreeOps D) D
  have a3 := withRecord_length (maxCoverageOps D) D
  have a4 := withRecord_length (lowDegreeWitnessOps D) D
  have a5 := withRecord_length (mediumDegreeWitnessOps D) D
  have a6 := withRecord_length (ownerOps D) D
  have a7 := withRecord_length (spanningForestOps D) D
  have a8 := withRecord_length (bakerOps D) D
  have a9 := withRecord_length (bipartiteOps (V := V)) D
  have a10 := withRecord_length (fourSeedsOps D) D
  have a11 := withRecord_length (auxiliaryOps D) D
  have a12 := withRecord_length (unionRepruneOps D) D
  have b1 := reverseDeleteOps_length D
  have b2 := closedDegreeOps_length D
  have b3 := maxCoverageOps_length D
  have b4 := lowDegreeWitnessOps_length D
  have b5 := mediumDegreeWitnessOps_length D
  have b6 := ownerOps_length D
  have b7 := spanningForestOps_length D
  have b8 := bakerOps_length D
  have b9 := bipartiteOps_length (V := V)
  have b10 := fourSeedsOps_length D
  have b11 := auxiliaryOps_length D
  have b12 := unionRepruneOps_length D
  have c := recordOps_length D
  unfold pipelineOps
  simp only [List.length_append]
  omega

/-- The steps of the whole of Furones are linear in `n + m`, for every graph, every order of the
auxiliary construction, every sequence of states of the swap searches and every way of stopping
their loops. The choices of `c0` and `c0_guided` take at most `(s + 4)(4n + 8m)` steps each
(`pyChoiceSteps_total`), the strategies that are lists of operations on `G` take at most
`400 (n + 2m)` (`pipelineOps_length_le`), the work on the auxiliary graph is at most `312 m`
(`auxGraphSteps_le`), and each of the two swap searches takes at most `310 (n + m)`
(`callWork_le`). -/
theorem furones_steps_linear {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (seeds₁ seeds₂ : List (Finset V))
    (D₁ D₂ : Finset V → Finset V) (D : Finset V) (pos : V → ℕ)
    (go₁ go₂ : Fin 4 → ℕ → Bool) (st₁ st₂ : Fin 4 → ℕ → IterState V) (fuel₁ fuel₂ : Fin 4 → ℕ) :
    (∑ I ∈ guidedFamily X seeds₁, pyChoiceSteps G X I (D₁ I)) +
      (∑ I ∈ guidedFamily X seeds₂, pyChoiceSteps G X I (D₂ I)) +
      opsSteps G (pipelineOps D) + auxGraphSteps G pos +
      callWork G go₁ st₁ fuel₁ + callWork G go₂ st₂ fuel₂ ≤
    (8 * (seeds₁.length + 4) + 8 * (seeds₂.length + 4) + 2 * 400 + 312 + 2 * 310) *
      (Fintype.card V + G.edgeFinset.card) := by
  have hc : ∀ s : ℕ, (s + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card) ≤
      8 * (s + 4) * (Fintype.card V + G.edgeFinset.card) := by
    intro s
    calc (s + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card)
        ≤ (s + 4) * (8 * (Fintype.card V + G.edgeFinset.card)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 8 * (s + 4) * (Fintype.card V + G.edgeFinset.card) := by ring
  have h1 := (pyChoiceSteps_total G X seeds₁ D₁).trans (hc seeds₁.length)
  have h2 := (pyChoiceSteps_total G X seeds₂ D₂).trans (hc seeds₂.length)
  have h3 := opsSteps_le_of_length G (pipelineOps D) 400 (pipelineOps_length_le D)
  have h4 : 400 * (Fintype.card V + 2 * G.edgeFinset.card) ≤
      2 * 400 * (Fintype.card V + G.edgeFinset.card) := by
    omega
  have h5 := auxGraphSteps_le G pos
  have h6 := callWork_le G go₁ st₁ fuel₁
  have h7 := callWork_le G go₂ st₂ fuel₂
  have e : (8 * (seeds₁.length + 4) + 8 * (seeds₂.length + 4) + 2 * 400 + 312 + 2 * 310) *
      (Fintype.card V + G.edgeFinset.card) =
      8 * (seeds₁.length + 4) * (Fintype.card V + G.edgeFinset.card) +
      8 * (seeds₂.length + 4) * (Fintype.card V + G.edgeFinset.card) +
      2 * 400 * (Fintype.card V + G.edgeFinset.card) +
      312 * (Fintype.card V + G.edgeFinset.card) +
      2 * (310 * (Fintype.card V + G.edgeFinset.card)) := by ring
  omega

end Vega
