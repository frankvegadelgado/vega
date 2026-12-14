module

public import Vega.Basic

@[expose] public section

/-!
# The part of the solution inside the modulator

Let `X` be a set of vertices (a feedback vertex set when `G - X` is a forest) and `I ⊆ X` the part of
a solution inside `X`. A solution of the forest part (`ForestPart`) is a set `D` of vertices
outside `X` that dominates every vertex outside `X` that `I` does not dominate; the tree dynamic
program of Furones computes a minimum one (`IsMinForestPart`). The vertices of `X` that neither
`I` nor `D` dominate form the pending set `P` (`IsPending`), and `I ∪ D ∪ P` is a dominating set
of `G` (`choiceOutput_isDominating`). For a dominating set `C`, `D` has at most `|C \ X|` vertices
at `I = C ∩ X` (`choice_card_le`) and at `I = X` (`choice_all_card_le`).
-/

namespace Vega

open Finset


/-- `D` is a solution for the forest part at `I`: it avoids `X` and it dominates every vertex
outside `X` that `I` does not dominate. -/
def ForestPart {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D : Finset V) : Prop :=
  (∀ v ∈ D, v ∉ X) ∧
    ∀ v, v ∉ X → (∀ x ∈ I, ¬ G.Adj x v) → v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- `D` is a minimum solution for the forest part at `I`. -/
def IsMinForestPart {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D : Finset V) : Prop :=
  ForestPart G X I D ∧ ∀ D' : Finset V, ForestPart G X I D' → D.card ≤ D'.card

/-- `P` is the set of vertices of `X` that are not in `I` and have no neighbour in `I` or in `D`. -/
def IsPending {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D P : Finset V) : Prop :=
  ∀ x, x ∈ P ↔ (x ∈ X ∧ x ∉ I ∧ (∀ y ∈ I, ¬ G.Adj y x) ∧ ∀ u ∈ D, ¬ G.Adj u x)

/-- The set built for the choice `I ⊆ X`: `T = I ∪ D ∪ P` with `D` a minimum solution for the
forest part and `P` the pending set. -/
def IsChoiceOutput {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D P T : Finset V) : Prop :=
  I ⊆ X ∧ IsMinForestPart G X I D ∧ IsPending G X I D P ∧ T = I ∪ D ∪ P

/-- A dominating set `C` gives a solution `C \ X` for the forest part of `C ∩ X`. -/
theorem forestPart_of_dominating {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X C : Finset V) (hC : IsDominating G C) :
    ForestPart G X (C ∩ X) (C \ X) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    exact (mem_sdiff.1 hv).2
  · intro v hvX hno
    rcases hC v with hvC | ⟨u, huC, huv⟩
    · exact Or.inl (mem_sdiff.2 ⟨hvC, hvX⟩)
    · by_cases huX : u ∈ X
      · exact absurd huv (hno u (mem_inter.2 ⟨huC, huX⟩))
      · exact Or.inr ⟨u, mem_sdiff.2 ⟨huC, huX⟩, huv⟩

/-- A dominating set `C` gives a solution `C \ X` for the forest part of `X`. -/
theorem forestPart_all_of_dominating {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X C : Finset V)
    (hC : IsDominating G C) : ForestPart G X X (C \ X) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    exact (mem_sdiff.1 hv).2
  · intro v hvX hno
    rcases hC v with hvC | ⟨u, huC, huv⟩
    · exact Or.inl (mem_sdiff.2 ⟨hvC, hvX⟩)
    · by_cases huX : u ∈ X
      · exact absurd huv (hno u huX)
      · exact Or.inr ⟨u, mem_sdiff.2 ⟨huC, huX⟩, huv⟩

/-- A minimum solution for the forest part exists as soon as some solution does. -/
theorem exists_minForestPart {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X I D0 : Finset V) (h : ForestPart G X I D0) :
    ∃ D, IsMinForestPart G X I D := by
  classical
  have hex : ∃ n, ∃ D : Finset V, ForestPart G X I D ∧ D.card = n := ⟨D0.card, D0, h, rfl⟩
  obtain ⟨D, hD, hcard⟩ := Nat.find_spec hex
  refine ⟨D, hD, ?_⟩
  intro S hS
  rw [hcard]
  exact Nat.find_min' hex ⟨S, hS, rfl⟩

/-- The pending set exists. -/
theorem exists_pending {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X I D : Finset V) : ∃ P, IsPending G X I D P := by
  classical
  exact ⟨X.filter (fun x => x ∉ I ∧ (∀ y ∈ I, ¬ G.Adj y x) ∧ ∀ u ∈ D, ¬ G.Adj u x),
    fun x => mem_filter⟩

/-- The set of a choice exists as soon as the forest part has a solution. -/
theorem exists_choiceOutput {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X I D0 : Finset V) (hI : I ⊆ X)
    (h : ForestPart G X I D0) : ∃ D P T, IsChoiceOutput G X I D P T := by
  obtain ⟨D, hD⟩ := exists_minForestPart G X I D0 h
  obtain ⟨P, hP⟩ := exists_pending G X I D
  exact ⟨D, P, I ∪ D ∪ P, hI, hD, hP, rfl⟩

/-- The set of a choice is a dominating set of `G`. -/
theorem choiceOutput_isDominating {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X I D P T : Finset V)
    (h : IsChoiceOutput G X I D P T) : IsDominating G T := by
  obtain ⟨-, ⟨⟨-, hfor⟩, -⟩, hP, rfl⟩ := h
  intro v
  by_cases hvI : v ∈ I
  · exact Or.inl (mem_union_left _ (mem_union_left _ hvI))
  · by_cases hadjI : ∃ y ∈ I, G.Adj y v
    · obtain ⟨y, hy, hyv⟩ := hadjI
      exact Or.inr ⟨y, mem_union_left _ (mem_union_left _ hy), hyv⟩
    · push Not at hadjI
      by_cases hvX : v ∈ X
      · by_cases hadjD : ∃ u ∈ D, G.Adj u v
        · obtain ⟨u, hu, huv⟩ := hadjD
          exact Or.inr ⟨u, mem_union_left _ (mem_union_right _ hu), huv⟩
        · push Not at hadjD
          exact Or.inl (mem_union_right _ ((hP v).2 ⟨hvX, hvI, hadjI, hadjD⟩))
      · rcases hfor v hvX hadjI with hv | ⟨u, hu, huv⟩
        · exact Or.inl (mem_union_left _ (mem_union_right _ hv))
        · exact Or.inr ⟨u, mem_union_left _ (mem_union_right _ hu), huv⟩

/-- The pending set has at most `|X \ I|` vertices. -/
theorem pending_card_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X I D P : Finset V) (hP : IsPending G X I D P) :
    P.card ≤ (X \ I).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hxX, hxI, -, -⟩ := (hP x).1 hx
  exact mem_sdiff.2 ⟨hxX, hxI⟩

/-- At `I = C ∩ X` the set of the choice has at most `|C| + |X \ I|` vertices, for every
dominating set `C`. -/
theorem choice_card_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X C I D P T : Finset V) (hC : IsDominating G C)
    (hI : I = C ∩ X) (h : IsChoiceOutput G X I D P T) : T.card ≤ C.card + (X \ I).card := by
  obtain ⟨-, hD, hP, rfl⟩ := h
  subst hI
  have h1 : D.card ≤ (C \ X).card := hD.2 _ (forestPart_of_dominating G X C hC)
  have h2 : (C ∩ X).card + (C \ X).card = C.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_inter C X
  have h3 : P.card ≤ (X \ (C ∩ X)).card := pending_card_le G X (C ∩ X) D P hP
  have h4 := card_union_le ((C ∩ X) ∪ D) P
  have h5 := card_union_le (C ∩ X) D
  omega

/-- At `I = X` the set of the choice has at most `|C| + |X|` vertices, for every dominating
set `C`. -/
theorem choice_all_card_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X C D P T : Finset V) (hC : IsDominating G C)
    (h : IsChoiceOutput G X X D P T) : T.card ≤ C.card + X.card := by
  obtain ⟨-, hD, hP, rfl⟩ := h
  have h1 : D.card ≤ (C \ X).card := hD.2 _ (forestPart_all_of_dominating G X C hC)
  have h2 : (C \ X).card ≤ C.card := card_le_card (fun x hx => (mem_sdiff.1 hx).1)
  have h3 : P.card ≤ (X \ X).card := pending_card_le G X X D P hP
  have h4 : (X \ X).card = 0 := by simp
  have h5 := card_union_le (X ∪ D) P
  have h6 := card_union_le X D
  omega

end Vega
