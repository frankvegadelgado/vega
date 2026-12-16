module

public import Mathlib
public import Vega.Guided
public import Vega.Checks
public import Vega.Strategy

@[expose] public section

/-!
# An instance-sensitive bound for `c0`

The bound `|T| ≤ |C| + |X \ (C ∩ X)|` charges to the strategy every vertex of `X` outside the
dominating set `C`. Only the vertices of `X` that are *exposed* to `C ∩ X` can be pending at
`I = C ∩ X`: those in `X \ C` with no neighbour in `C ∩ X` (`exposed`). This gives

* `choice_card_le_exposed`, `c0_exposed`: `|T| ≤ |C| + |exposed G X (C ∩ X)|`, never larger than
  the bound of `Vega.C0` (`exposed_card_le`);
* `c0_guidedFamily_exposed`: the same for every seed `C` of the guided family;
* `c0_guidedFamily_exact`, `furones_guidedFamily_exact`: when some seed `C` is a minimum
  dominating set and every vertex of `X` is in `C` or adjacent to a vertex of `C ∩ X`, the output
  has exactly `γ(G)` vertices, whatever the size of `X`.
-/

namespace Vega

open Finset

/-- The vertices of `X` outside `J` that have no neighbour in `J`. -/
def exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X J : Finset V) : Finset V :=
  X.filter (fun x => x ∉ J ∧ ∀ y ∈ J, ¬ G.Adj y x)

/-- The exposed vertices are among the vertices of `X \ J`. -/
theorem exposed_card_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X J : Finset V) : (exposed G X J).card ≤ (X \ J).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hxX, hxJ, -⟩ := mem_filter.1 hx
  exact mem_sdiff.2 ⟨hxX, hxJ⟩

/-- No vertex is exposed when every vertex of `X` is in `J` or adjacent to a vertex of `J`. -/
theorem exposed_eq_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X J : Finset V) (h : ∀ x ∈ X, x ∈ J ∨ ∃ y ∈ J, G.Adj y x) : exposed G X J = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hxX, hxJ, hno⟩ := mem_filter.1 hx
  rcases h x hxX with h1 | ⟨y, hy, hyx⟩
  · exact hxJ h1
  · exact hno y hy hyx

/-- The pending set at `I` consists of exposed vertices. -/
theorem pending_subset_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X I D P : Finset V) (hP : IsPending G X I D P) :
    P ⊆ exposed G X I := by
  intro x hx
  obtain ⟨hxX, hxI, hno, -⟩ := (hP x).1 hx
  exact mem_filter.2 ⟨hxX, hxI, hno⟩

/-- At `I = C ∩ X` the set of the choice has at most `|C| + |exposed G X I|` vertices. -/
theorem choice_card_le_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X C I D P T : Finset V) (hC : IsDominating G C)
    (hI : I = C ∩ X) (h : IsChoiceOutput G X I D P T) :
    T.card ≤ C.card + (exposed G X I).card := by
  obtain ⟨-, hD, hP, rfl⟩ := h
  subst hI
  have h1 : D.card ≤ (C \ X).card := hD.2 _ (forestPart_of_dominating G X C hC)
  have h2 : (C ∩ X).card + (C \ X).card = C.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_inter C X
  have h3 : P.card ≤ (exposed G X (C ∩ X)).card :=
    card_le_card (pending_subset_exposed G X (C ∩ X) D P hP)
  have h4 := card_union_le ((C ∩ X) ∪ D) P
  have h5 := card_union_le (C ∩ X) D
  omega

/-- When `C ∩ X ∈ K`, the output of `c0` has at most `|C| + |exposed G X (C ∩ X)|` vertices. -/
theorem c0_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (K : Set (Finset V)) (I D P T C : Finset V) (h : IsC0Output G X K I D P T)
    (hI : C ∩ X ∈ K) (hC : IsDominating G C) :
    T.card ≤ C.card + (exposed G X (C ∩ X)).card := by
  obtain ⟨D', P', T', hout⟩ := exists_choiceOutput G X (C ∩ X) (C \ X) inter_subset_right
    (forestPart_of_dominating G X C hC)
  have h1 := h.2.2 (C ∩ X) D' P' T' hI hout
  have h2 := choice_card_le_exposed G X C (C ∩ X) D' P' T' hC rfl hout
  omega

/-- With the family of the seeds, the output of `c0` has at most `|C| + |exposed G X (C ∩ X)|`
vertices for every seed `C` that is a dominating set. -/
theorem c0_guidedFamily_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hC : IsDominating G C) :
    T.card ≤ C.card + (exposed G X (C ∩ X)).card :=
  c0_exposed G X _ I D P T C h (Finset.mem_coe.2 (inter_mem_guidedFamily X seeds C hCs)) hC

/-- When a seed `C` is a minimum dominating set and every vertex of `X` is in `C` or adjacent to a
vertex of `C ∩ X`, the output of `c0` is a minimum dominating set, for every size of `X`. -/
theorem c0_guidedFamily_exact {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hC : IsMinimumDominating G C)
    (hX : ∀ x ∈ X, x ∈ C ∩ X ∨ ∃ y ∈ C ∩ X, G.Adj y x) : T.card = C.card := by
  have h1 := c0_guidedFamily_exposed G X seeds I D P T C h hCs hC.1
  rw [exposed_eq_empty G X (C ∩ X) hX, Finset.card_empty] at h1
  have h2 : C.card ≤ T.card := hC.2 T (c0_isDominating G X _ I D P T h)
  omega

/-- The same for a dominating set no larger than the output of `c0`, such as the output of
Furones. -/
theorem furones_guidedFamily_exact {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (I D P T S C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hC : IsMinimumDominating G C)
    (hX : ∀ x ∈ X, x ∈ C ∩ X ∨ ∃ y ∈ C ∩ X, G.Adj y x)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) : IsDominating G S ∧ S.card = C.card := by
  have h1 := c0_guidedFamily_exact G X seeds I D P T C h hCs hC hX
  have h2 : C.card ≤ S.card := hC.2 S hS
  exact ⟨hS, by omega⟩

end Vega
