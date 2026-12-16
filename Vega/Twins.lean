module

public import Mathlib
public import Vega.Checks
public import Vega.Peeling

@[expose] public section

/-!
# The quotient by true twins (Lemma `lem:twins`)

Two vertices are true twins when they have the same closed neighbourhood. A set `R` of
representatives has one vertex of each class of true twins (`IsTwinReps`), and the quotient
`Q` is the subgraph of `G` induced by `R` (`twinQuotient`), as in the proof of the lemma. The file
proves

* `twin_lift`: a dominating set of `Q` is a dominating set of `G` with the same number of
  vertices;
* `twin_down`: a dominating set of `G` gives a dominating set of `Q` with at most as many
  vertices;
* `twin_gamma`: a minimum dominating set of `Q` is a minimum dominating set of `G`, with the same
  number of vertices;
* `twin_forest`: a feedback vertex set `X` of `G` gives a feedback vertex set of `Q` with at most
  `|X|` vertices.
-/

namespace Vega

/-- The closed neighbourhood of `v`. -/
def closedNbr {V : Type*} (G : SimpleGraph V) (v : V) : Set V :=
  {u | u = v ∨ G.Adj v u}

/-- `R` has exactly one vertex of each class of true twins. -/
structure IsTwinReps {V : Type*} (G : SimpleGraph V) (R : Finset V) : Prop where
  /-- Every vertex has a true twin in `R`. -/
  cover : ∀ v, ∃ r ∈ R, closedNbr G v = closedNbr G r
  /-- Two true twins in `R` are equal. -/
  inj : ∀ r ∈ R, ∀ s ∈ R, closedNbr G r = closedNbr G s → r = s

/-- The quotient by true twins: the subgraph induced by the representatives. -/
def twinQuotient {V : Type*} (G : SimpleGraph V) (R : Finset V) : SimpleGraph (R : Set V) :=
  G.induce (R : Set V)

/-- A vertex belongs to its closed neighbourhood. -/
theorem mem_closedNbr_self {V : Type*} (G : SimpleGraph V) (v : V) : v ∈ closedNbr G v :=
  Or.inl rfl

/-- A neighbour of `u` belongs to the closed neighbourhood of `u`. -/
theorem closedNbr_of_adj {V : Type*} (G : SimpleGraph V) (u v : V) (h : G.Adj u v) :
    v ∈ closedNbr G u :=
  Or.inr h

/-- A dominating set of the quotient, seen in `G`. -/
def liftSet {V : Type*} [DecidableEq V] (R : Finset V) (D : Finset (R : Set V)) : Finset V :=
  D.image Subtype.val

/-- `liftSet` does not change the number of vertices. -/
theorem liftSet_card {V : Type*} [DecidableEq V] (R : Finset V) (D : Finset (R : Set V)) :
    (liftSet R D).card = D.card :=
  Finset.card_image_of_injective _ Subtype.val_injective

/-- A dominating set of the quotient lifts to a dominating set of `G` with the same size. -/
theorem twin_lift {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (hR : IsTwinReps G R) (D : Finset (R : Set V))
    (hD : IsDominating (twinQuotient G R) D) :
    IsDominating G (liftSet R D) ∧ (liftSet R D).card = D.card := by
  refine ⟨?_, liftSet_card R D⟩
  intro v
  obtain ⟨r, hr, hvr⟩ := hR.cover v
  have hrmem : v ∈ closedNbr G r := by
    rw [← hvr]
    exact mem_closedNbr_self G v
  have hrR : r ∈ (R : Set V) := Finset.mem_coe.2 hr
  rcases hD ⟨r, hrR⟩ with h | ⟨d, hd, hadj⟩
  · rcases hrmem with h1 | h1
    · left
      rw [h1]
      exact Finset.mem_image.2 ⟨⟨r, hrR⟩, h, rfl⟩
    · right
      exact ⟨r, Finset.mem_image.2 ⟨⟨r, hrR⟩, h, rfl⟩, h1⟩
  · have hadj' : G.Adj d.1 r := hadj
    have hd1 : d.1 ∈ liftSet R D := Finset.mem_image.2 ⟨d, hd, rfl⟩
    have hdv : d.1 ∈ closedNbr G v := by
      rw [hvr]
      exact Or.inr hadj'.symm
    rcases hdv with h1 | h1
    · left
      rw [← h1]
      exact hd1
    · right
      exact ⟨d.1, hd1, h1.symm⟩

/-- A dominating set of `G` gives a dominating set of the quotient with at most as many vertices. -/
theorem twin_down {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (hR : IsTwinReps G R) (C : Finset V)
    (hC : IsDominating G C) :
    ∃ D : Finset (R : Set V), IsDominating (twinQuotient G R) D ∧ D.card ≤ C.card := by
  choose rep hrepR hrepeq using hR.cover
  refine ⟨C.image (fun d => (⟨rep d, Finset.mem_coe.2 (hrepR d)⟩ : (R : Set V))), ?_,
    Finset.card_image_le⟩
  intro r
  have hrR : r.1 ∈ R := Finset.mem_coe.1 r.2
  rcases hC r.1 with h | ⟨d, hd, hadj⟩
  · left
    refine Finset.mem_image.2 ⟨r.1, h, ?_⟩
    apply Subtype.ext
    exact hR.inj _ (hrepR r.1) _ hrR (hrepeq r.1).symm
  · have hrmem : r.1 ∈ closedNbr G d := Or.inr hadj
    rw [hrepeq d] at hrmem
    have hdmem : (⟨rep d, Finset.mem_coe.2 (hrepR d)⟩ : (R : Set V)) ∈
        C.image (fun d => (⟨rep d, Finset.mem_coe.2 (hrepR d)⟩ : (R : Set V))) :=
      Finset.mem_image.2 ⟨d, hd, rfl⟩
    rcases hrmem with h1 | h1
    · left
      have : (⟨rep d, Finset.mem_coe.2 (hrepR d)⟩ : (R : Set V)) = r := Subtype.ext h1.symm
      rw [← this]
      exact hdmem
    · right
      exact ⟨⟨rep d, Finset.mem_coe.2 (hrepR d)⟩, hdmem, h1⟩

/-- The minimum dominating sets of the quotient lift to minimum dominating sets of `G`. -/
theorem twin_gamma {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (hR : IsTwinReps G R) (D : Finset (R : Set V))
    (hD : ∀ D' : Finset (R : Set V), IsDominating (twinQuotient G R) D' → D.card ≤ D'.card)
    (hDd : IsDominating (twinQuotient G R) D) :
    IsMinimumDominating G (liftSet R D) ∧ (liftSet R D).card = D.card := by
  obtain ⟨h1, h2⟩ := twin_lift G R hR D hDd
  refine ⟨⟨h1, ?_⟩, h2⟩
  intro C hC
  obtain ⟨D', hD', hle⟩ := twin_down G R hR C hC
  rw [h2]
  exact le_trans (hD D' hD') hle

/-- A feedback vertex set of `G` gives a feedback vertex set of the quotient with at most as many
vertices. -/
theorem twin_forest {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (hR : IsTwinReps G R) (X : Finset V)
    (hX : ForestOutside G X) :
    ∃ X' : Finset (R : Set V), X'.card ≤ X.card ∧ ForestOutside (twinQuotient G R) X' := by
  choose rep hrepR hrepeq using hR.cover
  let X' : Finset (R : Set V) :=
    X.image (fun d => (⟨rep d, Finset.mem_coe.2 (hrepR d)⟩ : (R : Set V)))
  refine ⟨X', Finset.card_image_le, ?_⟩
  have hnot : ∀ r : (R : Set V), r ∉ X' → r.1 ∉ X := by
    intro r hr hrX
    apply hr
    refine Finset.mem_image.2 ⟨r.1, hrX, ?_⟩
    apply Subtype.ext
    exact hR.inj _ (hrepR r.1) _ (Finset.mem_coe.1 r.2) (hrepeq r.1).symm
  let f : (twinQuotient G R).induce {v | v ∉ X'} →g G.induce {v | v ∉ X} :=
    { toFun := fun v => ⟨v.1.1, hnot v.1 v.2⟩
      map_rel' := fun hr => hr }
  exact SimpleGraph.IsAcyclic.comap f
    (fun a b hab => Subtype.ext (Subtype.ext (Subtype.mk.inj hab))) hX

end Vega
