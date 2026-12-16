module

public import Mathlib
public import Vega.Modulator
public import Vega.TreeDP

@[expose] public section

/-!
# Adjacency-list costs of `near`, `P_I` and `S_I`

The vertices adjacent to a set are marked by reading its adjacency lists; the cost of the scan is
the number of adjacency entries read, that is the sum of the degrees.
-/

namespace Vega

open Finset

/-- The vertices that have a neighbour in `I`, obtained by reading the adjacency lists of `I`. -/
def markNear {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) : Finset V :=
  I.biUnion (fun x => G.neighborFinset x)

/-- Number of adjacency entries read to compute `markNear G I`. -/
def scanCost {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) : ℕ :=
  ∑ x ∈ I, G.degree x

/-- A vertex is marked exactly when it has a neighbour in `I`. -/
theorem mem_markNear {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (v : V) :
    v ∈ markNear G I ↔ ∃ x ∈ I, G.Adj x v := by
  unfold markNear
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, hv⟩
    exact ⟨x, hx, (SimpleGraph.mem_neighborFinset G x v).1 hv⟩
  · rintro ⟨x, hx, hv⟩
    exact ⟨x, hx, (SimpleGraph.mem_neighborFinset G x v).2 hv⟩

/-- A scan reads at most `2m` adjacency entries. -/
theorem scanCost_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    scanCost G I ≤ 2 * G.edgeFinset.card := by
  unfold scanCost
  calc ∑ x ∈ I, G.degree x ≤ ∑ x, G.degree x :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ I)
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

/-- The number of marked vertices is at most the cost of the scan. -/
theorem markNear_card_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    (markNear G I).card ≤ scanCost G I := by
  unfold markNear scanCost
  refine le_trans Finset.card_biUnion_le ?_
  refine Finset.sum_le_sum ?_
  intro x _
  rw [SimpleGraph.card_neighborFinset_eq_degree]

/-- The pending set computed from the marks of `I` and of `D`. -/
def pendingOf {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X I D : Finset V) : Finset V :=
  X.filter (fun x => x ∉ I ∧ x ∉ markNear G I ∧ x ∉ markNear G D)

/-- The pending set computed from the marks is the pending set of the paper. -/
theorem pendingOf_isPending {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X I D : Finset V) :
    IsPending G X I D (pendingOf G X I D) := by
  intro x
  unfold pendingOf
  rw [Finset.mem_filter, mem_markNear, mem_markNear]
  constructor
  · rintro ⟨hx, hI, hn1, hn2⟩
    refine ⟨hx, hI, ?_, ?_⟩
    · intro y hy hadj
      exact hn1 ⟨y, hy, hadj⟩
    · intro u hu hadj
      exact hn2 ⟨u, hu, hadj⟩
  · rintro ⟨hx, hI, h1, h2⟩
    refine ⟨hx, hI, ?_, ?_⟩
    · rintro ⟨y, hy, hadj⟩
      exact h1 y hy hadj
    · rintro ⟨u, hu, hadj⟩
      exact h2 u hu hadj

/-- Total number of elementary steps to compute `near` for `I` and `D`, `P_I` and `S_I`:
two scans, one pass over `X` and the assembly of `S_I`. -/
def buildCost {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X I D : Finset V) : ℕ :=
  scanCost G I + scanCost G D + X.card + (I ∪ D ∪ pendingOf G X I D).card

/-- Computing `near`, `P_I` and `S_I` from the adjacency lists takes at most `4m + 2n` steps. -/
theorem buildCost_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X I D : Finset V) :
    buildCost G X I D ≤ 4 * G.edgeFinset.card + 2 * Fintype.card V := by
  unfold buildCost
  have h1 := scanCost_le G I
  have h2 := scanCost_le G D
  have h3 : X.card ≤ Fintype.card V := Finset.card_le_univ X
  have h4 : (I ∪ D ∪ pendingOf G X I D).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

end Vega
