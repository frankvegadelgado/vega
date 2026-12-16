module

public import Vega.Modulator
public import Vega.Roots

@[expose] public section

/-!
# The strategy `c0` of Furones

`c0` takes the part `I ⊆ X` of the solution inside the modulator from a family `K` of choices (the
whole modulator, the empty set, and the intersections of `X` with the sets of the other
strategies) and keeps the smallest set `I ∪ D ∪ P` (`IsC0Output`); the subsets of `X` are not
enumerated. Its output is a dominating set (`c0_isDominating`). When `X ∈ K` it has at most
`|C| + |X|` vertices for every dominating set `C` (`c0_additive`), hence at most `(1 + ε)|C|` when
`|X| ≤ ε|C|` (`c0_one_plus_eps`, `c0_ratio`); when `C ∩ X ∈ K` it has at most
`|C| + |X \ (C ∩ X)|` vertices (`c0_guided`); on a forest (`X = ∅`) it is minimum
(`c0_forest_optimal`).
-/

namespace Vega

open Finset


/-- `T` is the output of `c0` for the family `K` of choices: the set of a choice `I ∈ K` of
smallest size among the choices of `K`. -/
def IsC0Output {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V)) (I D P T : Finset V) :
    Prop :=
  I ∈ K ∧ IsChoiceOutput G X I D P T ∧
    ∀ I' D' P' T', I' ∈ K → IsChoiceOutput G X I' D' P' T' → T.card ≤ T'.card

/-- The output of `c0` is a dominating set of `G`. -/
theorem c0_isDominating {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T : Finset V) (h : IsC0Output G X K I D P T) : IsDominating G T :=
  choiceOutput_isDominating G X I D P T h.2.1

/-- When `X ∈ K`, the output of `c0` has at most `|C| + |X|` vertices, for every dominating
set `C`. -/
theorem c0_additive {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K) (hC : IsDominating G C) :
    T.card ≤ C.card + X.card := by
  obtain ⟨D', P', T', hout⟩ := exists_choiceOutput G X X (C \ X) (Finset.Subset.refl X)
    (forestPart_all_of_dominating G X C hC)
  have h1 := h.2.2 X D' P' T' hX hout
  have h2 := choice_all_card_le G X C D' P' T' hC hout
  omega

/-- When `C ∩ X ∈ K`, the output of `c0` has at most `|C| + |X \ (C ∩ X)|` vertices. -/
theorem c0_guided {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hI : C ∩ X ∈ K)
    (hC : IsDominating G C) : T.card ≤ C.card + (X \ (C ∩ X)).card := by
  obtain ⟨D', P', T', hout⟩ := exists_choiceOutput G X (C ∩ X) (C \ X) inter_subset_right
    (forestPart_of_dominating G X C hC)
  have h1 := h.2.2 (C ∩ X) D' P' T' hI hout
  have h2 := choice_card_le G X C (C ∩ X) D' P' T' hC rfl hout
  omega

/-- On a forest (`X = ∅`), the output of `c0` has at most `|C|` vertices for every dominating
set `C`, so it is a minimum dominating set. -/
theorem c0_forest_optimal {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hXe : X = ∅) (hX : X ∈ K)
    (hC : IsDominating G C) : T.card ≤ C.card := by
  have h1 := c0_additive G X K I D P T C h hX hC
  have h2 : X.card = 0 := by rw [hXe, Finset.card_empty]
  omega

/-- A modulator of at most `ε|C|` vertices gives at most `(1 + ε)|C|`. -/
theorem c0_one_plus_eps {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (ε : ℚ) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsDominating G C) (hXC : (X.card : ℚ) ≤ ε * C.card) :
    (T.card : ℚ) ≤ (1 + ε) * C.card := by
  have h1 : (T.card : ℚ) ≤ C.card + X.card := by
    exact_mod_cast c0_additive G X K I D P T C h hX hC
  linarith

/-- Ratio form, for `|C| > 0`. -/
theorem c0_ratio {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsDominating G C) (hpos : 0 < C.card) :
    (T.card : ℚ) ≤ (1 + (X.card : ℚ) / C.card) * C.card := by
  have h1 : (T.card : ℚ) ≤ C.card + X.card := by
    exact_mod_cast c0_additive G X K I D P T C h hX hC
  have hc : (0 : ℚ) < C.card := by exact_mod_cast hpos
  have : (1 + (X.card : ℚ) / C.card) * C.card = C.card + X.card := by
    field_simp
  linarith

end Vega
