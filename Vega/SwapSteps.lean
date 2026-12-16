module

public import Mathlib
public import Vega.StrategySteps

@[expose] public section

/-!
# The work of the bounded swap searches

`furones/weighted_search.py` runs a swap search in four segments. Each segment keeps a work counter,
starts it at the cost of its set-up (`3 (n + m)`), and runs iterations while the counter is at most
its limit; every iteration adds to the counter the quantities charged in the code. This module
defines that counter (`searchWork`), the quantities that one iteration charges (`iterCost`, with
the cost of one flip `flipCost`), and the work of a whole call (`callWork`), and proves that for
every graph, every sequence of states of the search and every way of stopping early the work is at
most `310 (n + m)`, for the budget `40 (n + m)` of the pipeline (`swapPart`).

The state of an iteration enters only through the vertices that it flips, the undominated vertex
that it samples and the set of undominated vertices whose weights it increases, and the proof holds
for all of them.
-/

namespace Vega

open Finset

/-- The work counter of a segment after `k` turns of its loop. The loop adds the cost of its
iteration while the counter is at most the limit and the other tests of the loop (stall, target,
empty set) hold; `go k = false` stands for the tests that fail, and the definition allows every
sequence of them. -/
def searchWork (init limit : ℕ) (cost : ℕ → ℕ) (go : ℕ → Bool) : ℕ → ℕ
  | 0 => init
  | k + 1 =>
    if searchWork init limit cost go k ≤ limit ∧ go k = true then
      searchWork init limit cost go k + cost k
    else searchWork init limit cost go k

/-- The counter never exceeds the larger of its start and the limit plus the cost of one
iteration. -/
theorem searchWork_le (init limit a : ℕ) (cost : ℕ → ℕ) (go : ℕ → Bool)
    (hcost : ∀ i, cost i ≤ a) (k : ℕ) :
    searchWork init limit cost go k ≤ max init (limit + a) := by
  induction k with
  | zero => simp [searchWork]
  | succ k ih =>
    simp only [searchWork]
    split_ifs with h
    · have h1 := hcost k
      have h2 := h.1
      omega
    · exact ih

/-- The data that one iteration of the search reads: the vertex `x` removed from the set, the vertex
`u` added to it, the undominated vertex `v` that is sampled, and the undominated vertices. -/
structure IterState (V : Type*) where
  x : V
  u : V
  v : V
  undom : Finset V

/-- The charge of one flip of the vertex `z`: `len(adj[y]) + 1` for `y` in the closed neighbourhood
of `z`, then `2 len(adj[z]) + 2`. -/
def flipCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) : ℕ :=
  (∑ y ∈ insert z (G.neighborFinset z), (G.degree y + 1)) + (2 * G.degree z + 2)

theorem sum_degree_succ {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ y : V, (G.degree y + 1) = 2 * G.edgeFinset.card + Fintype.card V := by
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges]
  simp

theorem flipCost_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) :
    flipCost G z ≤ 2 * G.edgeFinset.card + 3 * Fintype.card V := by
  have h1 : ∑ y ∈ insert z (G.neighborFinset z), (G.degree y + 1) ≤ ∑ y : V, (G.degree y + 1) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 := sum_degree_succ G
  have h3 := G.degree_lt_card_verts z
  unfold flipCost
  omega

/-- The charge of one iteration: the sample (at most `50` vertices), the removal and the addition
(two flips), the closed neighbourhood of the sampled vertex, the weights of the undominated
vertices, the pass every `64` iterations, and the recomputation of the scores. -/
def iterCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : IterState V) : ℕ :=
  50 + flipCost G st.x + (G.degree st.v + 1) + flipCost G st.u +
    (∑ y ∈ st.undom, (G.degree y + 1)) + Fintype.card V +
    3 * (Fintype.card V + G.edgeFinset.card)

/-- An iteration charges at most `62 (n + m)`. -/
theorem iterCost_le {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st : IterState V) :
    iterCost G st ≤ 62 * (Fintype.card V + G.edgeFinset.card) := by
  have h1 := flipCost_le G st.x
  have h2 := flipCost_le G st.u
  have h3 := G.degree_lt_card_verts st.v
  have h4 : ∑ y ∈ st.undom, (G.degree y + 1) ≤ 2 * G.edgeFinset.card + Fintype.card V := by
    calc ∑ y ∈ st.undom, (G.degree y + 1) ≤ ∑ y : V, (G.degree y + 1) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 2 * G.edgeFinset.card + Fintype.card V := sum_degree_succ G
  have h5 : 0 < Fintype.card V := Fintype.card_pos
  unfold iterCost
  omega

/-- The start of the work counter of a segment: the set-up of the search. -/
def swapInit (N : ℕ) : ℕ := 3 * N

/-- The limit of a segment for the budget `40 (n + m)`: a quarter of it. -/
def swapPart (N : ℕ) : ℕ := 10 * N

/-- The work of one call of `weighted_swap_search`: the passes over the vertices made by the call,
and for each of the four segments its own passes, its work counter and the passes after it. -/
def callWork {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (go : Fin 4 → ℕ → Bool) (st : Fin 4 → ℕ → IterState V) (fuel : Fin 4 → ℕ) : ℕ :=
  2 * Fintype.card V +
    ∑ i : Fin 4, (2 * Fintype.card V +
      searchWork (swapInit (Fintype.card V + G.edgeFinset.card))
        (swapPart (Fintype.card V + G.edgeFinset.card)) (fun k => iterCost G (st i k)) (go i)
        (fuel i) + 3 * Fintype.card V)

/-- One call of the swap search takes at most `310 (n + m)` steps, whatever the states of its
iterations and the tests that stop its loops. -/
theorem callWork_le {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (go : Fin 4 → ℕ → Bool) (st : Fin 4 → ℕ → IterState V)
    (fuel : Fin 4 → ℕ) :
    callWork G go st fuel ≤ 310 * (Fintype.card V + G.edgeFinset.card) := by
  have hseg : ∀ i : Fin 4, 2 * Fintype.card V +
      searchWork (swapInit (Fintype.card V + G.edgeFinset.card))
        (swapPart (Fintype.card V + G.edgeFinset.card)) (fun k => iterCost G (st i k)) (go i)
        (fuel i) + 3 * Fintype.card V ≤
      5 * Fintype.card V + 72 * (Fintype.card V + G.edgeFinset.card) := by
    intro i
    have h := searchWork_le (swapInit (Fintype.card V + G.edgeFinset.card))
      (swapPart (Fintype.card V + G.edgeFinset.card))
      (62 * (Fintype.card V + G.edgeFinset.card)) (fun k => iterCost G (st i k)) (go i)
      (fun k => iterCost_le G (st i k)) (fuel i)
    have hm : max (swapInit (Fintype.card V + G.edgeFinset.card))
        (swapPart (Fintype.card V + G.edgeFinset.card) +
          62 * (Fintype.card V + G.edgeFinset.card)) ≤
        72 * (Fintype.card V + G.edgeFinset.card) := by
      unfold swapInit swapPart
      omega
    omega
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hseg i)
  have hconst : ∑ _i : Fin 4, (5 * Fintype.card V + 72 * (Fintype.card V + G.edgeFinset.card)) =
      4 * (5 * Fintype.card V + 72 * (Fintype.card V + G.edgeFinset.card)) := by
    simp
  unfold callWork
  refine le_trans (Nat.add_le_add_left (hsum.trans hconst.le) _) ?_
  omega

end Vega
