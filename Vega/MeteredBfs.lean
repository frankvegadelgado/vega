module

public import Mathlib
public import Vega.MeteredSweeps

@[expose] public section

/-!
# Breadth-first search as a metered program

`degree_first_spanning_forest` and `max_cut_bipartite` run a breadth-first search from every
unvisited vertex. This module writes the search of the Python (a queue that grows while it is
read, the neighbours not yet seen appended in one scan of the adjacency list) and proves that all
the searches of a traversal take at most `n + 2m + n` steps together.

The proof is by a potential: `unseen G S` is the sum of `deg v + 1` over the vertices not in `S`.
Reading the adjacency list of `x` costs `deg x + 1`, and marks the neighbours not yet seen, whose
terms leave the potential and enter the queue; so `steps + unseen + queue` never grows.

The state that the search carries (`β`: the edges of the forest, the sides of a bipartition) is
updated once for each scanned adjacency entry and has no cost of its own beyond that scan.
-/

namespace Vega

open Finset

/-- The sum of `deg v + 1` over the vertices that are not in `S`. -/
noncomputable def unseen {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ∑ y : V, if y ∈ S then 0 else G.degree y + 1

theorem unseen_union {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S nw : Finset V) (h : ∀ y ∈ nw, y ∉ S) :
    unseen G (S ∪ nw) + ∑ y ∈ nw, (G.degree y + 1) = unseen G S := by
  have h1 : ∑ y ∈ nw, (G.degree y + 1) = ∑ y : V, if y ∈ nw then G.degree y + 1 else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext y
    simp
  rw [h1]
  unfold unseen
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hy : y ∈ nw
  · have hs := h y hy
    simp [hy, hs]
  · by_cases hs : y ∈ S <;> simp [hy, hs]

theorem unseen_insert {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (r : V) (hr : r ∉ S) :
    unseen G (insert r S) + (G.degree r + 1) = unseen G S := by
  have h := unseen_union G S {r} (by
    intro y hy
    rw [Finset.mem_singleton] at hy
    rw [hy]
    exact hr)
  rw [Finset.sum_singleton] at h
  have e : insert r S = S ∪ {r} := by
    ext y
    simp
  rw [e]
  exact h

theorem unseen_empty {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    unseen G (∅ : Finset V) = 2 * G.edgeFinset.card + Fintype.card V := by
  unfold unseen
  simpa using sum_degree_succ G

/-- The vertices that one scan of the adjacency list of `x` adds to the queue: the neighbours that
are not yet seen. -/
noncomputable def bfsNew {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seen : Finset V) (x : V) : Finset V :=
  (G.neighborFinset x).filter (fun y => y ∉ seen)

/-- The state after the scan of `x`: the neighbours are marked and queued, and the state `b` is
updated for each adjacency entry (`new` tells whether the neighbour was unseen). -/
noncomputable def bfsNext {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (edge : β → V → V → Bool → β) (seen : Finset V) (x : V) (q : List V) (b : β) :
    Finset V × List V × β :=
  (seen ∪ bfsNew G seen x, q ++ (bfsNew G seen x).toList,
    (G.neighborFinset x).toList.foldl (fun b y => edge b x y (decide (y ∉ seen))) b)

/-- The loop `for x in queue` of the Python, run for at most `k` pops: a pop reads the adjacency
list of `x` (`deg x + 1` steps). -/
noncomputable def bfsRun {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (edge : β → V → V → Bool → β) : ℕ → Finset V × List V × β → (Finset V × List V × β) × ℕ
  | 0, s => (s, 0)
  | _ + 1, (seen, [], b) => ((seen, [], b), 0)
  | k + 1, (seen, x :: q, b) =>
    ((bfsRun G edge k (bfsNext G edge seen x q b)).1,
      (bfsRun G edge k (bfsNext G edge seen x q b)).2 + (G.degree x + 1))

theorem bfsNext_potential {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (edge : β → V → V → Bool → β) (seen : Finset V) (x : V) (q : List V)
    (b : β) :
    unseen G (bfsNext G edge seen x q b).1 +
        ((bfsNext G edge seen x q b).2.1.map (fun v => G.degree v + 1)).sum =
      unseen G seen + (q.map (fun v => G.degree v + 1)).sum := by
  have h := unseen_union G seen (bfsNew G seen x) (fun y hy => (Finset.mem_filter.1 hy).2)
  unfold bfsNext
  dsimp only
  rw [List.map_append, List.sum_append, Finset.sum_map_toList]
  omega

/-- Along the loop, `steps + unseen + queue` does not grow. -/
theorem bfsRun_steps_le {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (edge : β → V → V → Bool → β) :
    ∀ (k : ℕ) (s : Finset V × List V × β),
      (bfsRun G edge k s).2 + unseen G (bfsRun G edge k s).1.1 ≤
        unseen G s.1 + (s.2.1.map (fun v => G.degree v + 1)).sum := by
  intro k
  induction k with
  | zero => intro s; simp [bfsRun]
  | succ k ih =>
    rintro ⟨seen, q, b⟩
    cases q with
    | nil => simp [bfsRun]
    | cons x q =>
      have h1 := ih (bfsNext G edge seen x q b)
      have h2 := bfsNext_potential G edge seen x q b
      simp only [bfsRun, List.map_cons, List.sum_cons]
      omega

/-- The search from `root` (marked first), for at most `n` pops, as every vertex is queued once. -/
noncomputable def bfsFrom {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (edge : β → V → V → Bool → β) (st : Finset V × β) (root : V) :
    (Finset V × List V × β) × ℕ :=
  bfsRun G edge (Fintype.card V) (insert root st.1, [root], st.2)

/-- One iteration of the loop over the roots: a root already seen costs `1`; otherwise a search
runs from it. -/
noncomputable def bfsStep {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (edge : β → V → V → Bool → β) (st : Finset V × β) (root : V) : (Finset V × β) × ℕ :=
  if root ∈ st.1 then (st, 1)
  else (((bfsFrom G edge st root).1.1, (bfsFrom G edge st root).1.2.2),
    (bfsFrom G edge st root).2 + 1)

theorem bfsStep_potential {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (edge : β → V → V → Bool → β) (st : Finset V × β) (root : V) :
    (bfsStep G edge st root).2 + unseen G (bfsStep G edge st root).1.1 ≤ unseen G st.1 + 1 := by
  unfold bfsStep
  split_ifs with h
  · dsimp only
    omega
  · have h1 := bfsRun_steps_le G edge (Fintype.card V) (insert root st.1, [root], st.2)
    have h2 := unseen_insert G st.1 root h
    have h3 : (([root] : List V).map (fun v => G.degree v + 1)).sum = G.degree root + 1 := by
      simp
    unfold bfsFrom
    dsimp only at h1 ⊢
    omega

/-- A loop whose iterations keep `steps + φ ≤ φ + 1` takes at most `φ + length` steps. -/
theorem foldl_potential_le {α V : Type*} (f : α → V → α × ℕ) (φ : α → ℕ)
    (hf : ∀ a v, (f a v).2 + φ (f a v).1 ≤ φ a + 1) :
    ∀ (l : List V) (p : α × ℕ),
      (l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) p).2 +
          φ (l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) p).1 ≤
        p.2 + φ p.1 + l.length := by
  intro l
  induction l with
  | nil => intro p; simp
  | cons v l ih =>
    intro p
    simp only [List.foldl_cons, List.length_cons]
    refine le_trans (ih _) ?_
    have h := hf p.1 v
    show p.2 + (f p.1 v).2 + φ (f p.1 v).1 + l.length ≤ p.2 + φ p.1 + (l.length + 1)
    omega

/-- The traversal: a search from every root of `roots` not yet seen. -/
noncomputable def bfsAll {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (edge : β → V → V → Bool → β) (b0 : β) (roots : List V) : (Finset V × β) × ℕ :=
  runLoop (bfsStep G edge) ((∅ : Finset V), b0) roots

/-- All the searches of a traversal take at most `2m + 2n` steps together, whatever the state that
they carry and the roots (at most `n` of them). -/
theorem bfsAll_steps_le {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (edge : β → V → V → Bool → β) (b0 : β) (roots : List V)
    (hr : roots.length ≤ Fintype.card V) :
    (bfsAll G edge b0 roots).2 ≤ 2 * G.edgeFinset.card + 2 * Fintype.card V := by
  have h := foldl_potential_le (bfsStep G edge) (fun st => unseen G st.1)
    (fun a v => bfsStep_potential G edge a v) roots (((∅ : Finset V), b0), 0)
  have h0 := unseen_empty G
  unfold bfsAll runLoop
  dsimp only at h
  omega

/-- `degree_first_spanning_forest`: the edges of the forest. The roots are taken by decreasing degree
(`sweepOrder`, the buckets of the Python); the setup is the degrees, the buckets and the nodes of the
forest (`6 n`). -/
noncomputable def degreeFirstForest {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Sym2 V) × ℕ :=
  ((bfsAll G (fun (t : Finset (Sym2 V)) x y new => if new then insert s(x, y) t else t)
      (∅ : Finset (Sym2 V)) (sweepOrder (fun v => G.degree v))).1.2,
    6 * Fintype.card V +
      (bfsAll G (fun (t : Finset (Sym2 V)) x y new => if new then insert s(x, y) t else t)
        (∅ : Finset (Sym2 V)) (sweepOrder (fun v => G.degree v))).2)

theorem sweepOrder_length {V : Type*} [DecidableEq V] [Fintype V] (score : V → ℕ) :
    (sweepOrder score).length = Fintype.card V := by
  rw [(sweepOrder_perm score).length_eq, Finset.length_toList, Finset.card_univ]

/-- The forest takes at most `8 n + 2 m` steps. -/
theorem degreeFirstForest_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (degreeFirstForest G).2 ≤ 8 * Fintype.card V + 2 * G.edgeFinset.card := by
  have h := bfsAll_steps_le G
    (fun (t : Finset (Sym2 V)) x y new => if new then insert s(x, y) t else t)
    (∅ : Finset (Sym2 V)) (sweepOrder (fun v => G.degree v)) (le_of_eq (sweepOrder_length (fun v => G.degree v)))
  unfold degreeFirstForest
  dsimp only
  omega

/-- The side of the bipartition and the flag of a conflict, updated at each adjacency entry of the
search of `max_cut_bipartite`: an unseen neighbour takes the other side; a seen neighbour on the
same side is a conflict. (The Python keeps the flag per component; the steps are the same.) -/
noncomputable def sideEdge {V : Type*} [DecidableEq V] :
    (V → Bool) × Bool → V → V → Bool → (V → Bool) × Bool :=
  fun b x y new =>
    if new then (Function.update b.1 y (!b.1 x), b.2) else (b.1, b.2 || decide (b.1 y = b.1 x))

/-- `max_cut_bipartite`: the search from every vertex in input order, then the selection of the
cheaper side of each component. The selection reads each vertex of each part at most three times
(the sums of the two parts, the minimum, the update of the chosen set): it is charged `3 n`, with
the weights (`n`) and the sets `seen` and `chosen` (`n`), and its output is not written out here. -/
noncomputable def bipartitePass {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ((V → Bool) × Bool) × ℕ :=
  ((bfsAll G (sideEdge (V := V)) ((fun _ => false), false) (Finset.univ : Finset V).toList).1.2,
    5 * Fintype.card V +
      (bfsAll G (sideEdge (V := V)) ((fun _ => false), false) (Finset.univ : Finset V).toList).2)

/-- The bipartite pass takes at most `7 n + 2 m` steps. -/
theorem bipartitePass_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (bipartitePass G).2 ≤ 7 * Fintype.card V + 2 * G.edgeFinset.card := by
  have h := bfsAll_steps_le G (sideEdge (V := V)) ((fun _ => false), false)
    (Finset.univ : Finset V).toList (by simp)
  unfold bipartitePass
  dsimp only
  omega

end Vega
