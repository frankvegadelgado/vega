module

public import Mathlib

@[expose] public section

/-!
# Canonical standalone challenge

This file intentionally imports only Mathlib so Palomar can compile it in an
isolated canonical environment. The implementation lives in the project
modules imported by `Solution.lean`.
-/

/-!
# Dominating sets and a modulator

`IsDominating G S`: every vertex of the simple graph `G` lies in `S` or has a neighbour in `S`.
`ForestOutside G X`: `G - X` is a forest (`X` is a feedback vertex set).
-/

namespace Vega


/-- Every vertex lies in `S` or has a neighbour in `S`. -/
def IsDominating {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

end Vega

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

end Vega

/-!
# The Furones output

The Furones output `S` is the smallest valid candidate, so it is a dominating set with at most as many
vertices as the output `T` of `c0`. It therefore inherits every bound of `c0`.
-/

namespace Vega

open Finset


/-- When `X ∈ K`, a dominating set no larger than the output of `c0`, such as the Furones output,
has at most `|C| + |X|` vertices for every dominating set `C`. -/
theorem furones_additive {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C) :
    IsDominating G S ∧ S.card ≤ C.card + X.card :=
  ⟨hS, hle.trans (c0_additive G X K I D P T C h hX hC)⟩

/-- When `C ∩ X ∈ K`, the same set has at most `|C| + |X \ (C ∩ X)|` vertices. -/
theorem furones_guided {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S C : Finset V) (h : IsC0Output G X K I D P T) (hI : C ∩ X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C) :
    IsDominating G S ∧ S.card ≤ C.card + (X \ (C ∩ X)).card :=
  ⟨hS, hle.trans (c0_guided G X K I D P T C h hI hC)⟩

/-- The same set has at most `(1 + ε)|C|` vertices when `|X| ≤ ε|C|`. -/
theorem furones_one_plus_eps {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S C : Finset V) (ε : ℚ) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hle : S.card ≤ T.card) (hC : IsDominating G C) (hXC : (X.card : ℚ) ≤ ε * C.card) :
    (S.card : ℚ) ≤ (1 + ε) * C.card := by
  have h1 : (T.card : ℚ) ≤ (1 + ε) * C.card := c0_one_plus_eps G X K I D P T C ε h hX hC hXC
  have h2 : (S.card : ℚ) ≤ T.card := by exact_mod_cast hle
  linarith

/-- On a forest (`X = ∅`), a dominating set no larger than the output of `c0`, such as the Furones
output, is a minimum dominating set. -/
theorem furones_forest_optimal {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S : Finset V) (h : IsC0Output G X K I D P T) (hXe : X = ∅) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) :
    IsDominating G S ∧ ∀ C, IsDominating G C → S.card ≤ C.card :=
  ⟨hS, fun C hC => hle.trans (c0_forest_optimal G X K I D P T C h hXe hX hC)⟩

end Vega

/-!
# Checks of the car scripts

`check_sandwich`, `check_forest_exact`, `check_family_le` and `check_row` are the statements that
`car_almost_tree.py` verifies on every graph: they hold for every graph and every family of choices.
`BestOnHalf` states that a strategy attains the smallest size on at least half of the rows of the
table of `run_strategy_winners.py`.
-/

namespace Vega

open Finset


/-- `C` is a minimum dominating set of `G`. -/
def IsMinimumDominating {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Finset V) : Prop :=
  IsDominating G C ∧ ∀ C', IsDominating G C' → C.card ≤ C'.card

/-- When `X ∈ K`, the output of `c0` has between `γ(G)` and `γ(G) + |X|` vertices. -/
theorem check_sandwich {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsMinimumDominating G C) : C.card ≤ T.card ∧ T.card ≤ C.card + X.card :=
  ⟨hC.2 T (c0_isDominating G X K I D P T h), c0_additive G X K I D P T C h hX hC.1⟩

/-- When `X = ∅`, the output of `c0` has exactly `γ(G)` vertices. -/
theorem check_forest_exact {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hXe : X = ∅) (hX : X ∈ K)
    (hC : IsMinimumDominating G C) : T.card = C.card := by
  obtain ⟨h1, h2⟩ := check_sandwich G X K I D P T C h hX hC
  have h3 : X.card = 0 := by rw [hXe, Finset.card_empty]
  omega

/-- A larger family of choices gives an output that is no larger. -/
theorem check_family_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K K' : Set (Finset V))
    (I D P T I' D' P' T' : Finset V) (h : IsC0Output G X K I D P T)
    (h' : IsC0Output G X K' I' D' P' T') (hK : K ⊆ K') : T'.card ≤ T.card :=
  h'.2.2 I D P T (hK h.1) h.2.1

end Vega

/-!
# A modulator of `⌊√n⌋` vertices

For a graph with `n` vertices and a feedback vertex set `X` with `|X| ≤ ⌊√n⌋` (`Nat.sqrt n`), a
dominating set `S` no larger than the output of `c0` has at most `|C| + ⌊√n⌋` vertices for every
dominating set `C` (`furones_sqrt_additive`), and at most `⌊√n⌋ |C|` vertices when `|C| ≥ 2` and
`⌊√n⌋ ≥ 2` (`furones_sqrt_ratio`). `SqrtRow.Holds` collects these statements for a row of
`car_sqrt.csv` (`sqrt_row`). `IsPadded` describes the padded graphs of the paper (a modulator
joined to nothing outside it, and a star): for `I = X` and for `I = ∅`, the set built by `c0`
has `|X| + 1` vertices (`padded_c0_card`), so the ratio is `(|X| + 1)/2` when the optimum is `2`
(`padded_ratio`). The last definitions are the measured results of `car_sqrt.py` and
`car_sqrt_time.py` as propositions about the rows of the output files; they are not proved here.
-/

namespace Vega

open Finset


/-- `c + s ≤ s c` for `c, s ≥ 2`. -/
theorem sqrt_add_le_mul (c s : ℕ) (hc : 2 ≤ c) (hs : 2 ≤ s) : c + s ≤ s * c := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hs
  nlinarith [Nat.zero_le (a * b)]

/-- With `|X| ≤ ⌊√n⌋`, a dominating set no larger than the output of `c0` has at most `|C| + ⌊√n⌋`
vertices. -/
theorem furones_sqrt_additive {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S C : Finset V) (n : ℕ) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C)
    (hn : X.card ≤ Nat.sqrt n) : S.card ≤ C.card + Nat.sqrt n := by
  have h1 := (furones_additive G X K I D P T S C h hX hS hle hC).2
  omega

/-- With `|X| ≤ ⌊√n⌋ ≥ 2` and `|C| ≥ 2`, the same set has at most `⌊√n⌋ |C|` vertices. -/
theorem furones_sqrt_ratio {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S C : Finset V) (n : ℕ) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C)
    (hn : X.card ≤ Nat.sqrt n) (hs : 2 ≤ Nat.sqrt n) (hc : 2 ≤ C.card) :
    S.card ≤ Nat.sqrt n * C.card :=
  (furones_sqrt_additive G X K I D P T S C n h hX hS hle hC hn).trans
    (sqrt_add_le_mul C.card (Nat.sqrt n) hc hs)

/-- The padded graphs: no edge joins `X` to a vertex outside `X`, and the vertices outside `X` form a
star with centre `c`. -/
structure IsPadded {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) : Prop where
  centre_not_mem : c ∉ X
  star : ∀ v, v ∉ X → v = c ∨ G.Adj c v
  disjoint : ∀ x ∈ X, ∀ v, v ∉ X → ¬ G.Adj x v

/-- On a padded graph, the set built by `c0` for `I = X` or `I = ∅` has `|X| + 1` vertices. -/
theorem padded_c0_card {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (I D P T : Finset V)
    (hp : IsPadded G X c) (hI : I = X ∨ I = ∅) (h : IsChoiceOutput G X I D P T) :
    T.card = X.card + 1 := by
  obtain ⟨hIX, ⟨hDf, hmin⟩, hP, hT⟩ := h
  have hc : ForestPart G X I {c} := by
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [Finset.mem_singleton] at hv
      rw [hv]
      exact hp.centre_not_mem
    · intro v hv _
      rcases hp.star v hv with hvc | hadj
      · rw [hvc]
        exact Or.inl (Finset.mem_singleton_self c)
      · exact Or.inr ⟨c, Finset.mem_singleton_self c, hadj⟩
  have h1 : D.card ≤ 1 := by simpa using hmin {c} hc
  have hdom := hDf.2 c hp.centre_not_mem
    (fun x hx => hp.disjoint x (hIX hx) c hp.centre_not_mem)
  have h2 : 1 ≤ D.card := by
    rcases hdom with h | ⟨u, hu, _⟩
    · exact Finset.card_pos.2 ⟨c, h⟩
    · exact Finset.card_pos.2 ⟨u, hu⟩
  have hdisj : Disjoint X D := Finset.disjoint_left.2 (fun a haX haD => hDf.1 a haD haX)
  rcases hI with hI | hI
  · have hPe : P = ∅ := by
      ext x
      constructor
      · intro hx
        have hx' := (hP x).1 hx
        exact absurd (show x ∈ I by rw [hI]; exact hx'.1) hx'.2.1
      · intro hx
        exact absurd hx (by simp)
    rw [hT, hPe, hI, Finset.union_empty, Finset.card_union_of_disjoint hdisj]
    omega
  · have hPe : P = X := by
      ext x
      constructor
      · intro hx
        exact ((hP x).1 hx).1
      · intro hx
        exact (hP x).2 ⟨hx, by rw [hI]; simp, by rw [hI]; simp,
          fun u hu hadj => hp.disjoint x hx u (hDf.1 u hu) hadj.symm⟩
    rw [hT, hPe, hI, Finset.empty_union, Finset.union_comm D X,
      Finset.card_union_of_disjoint hdisj]
    omega

end Vega

namespace Vega.Public

open Vega

theorem choiceOutput_isDominating {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (X I D P T : Finset V) (h : IsChoiceOutput G X I D P T) : IsDominating G T := by
  exact Vega.choiceOutput_isDominating G X I D P T h

theorem exists_choiceOutput {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D0 : Finset V)
    (hI : I ⊆ X) (h : ForestPart G X I D0) : ∃ D P T, IsChoiceOutput G X I D P T := by
  exact Vega.exists_choiceOutput G X I D0 hI h

theorem choice_card_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X C I D P T : Finset V)
    (hC : IsDominating G C) (hI : I = C ∩ X) (h : IsChoiceOutput G X I D P T) :
    T.card ≤ C.card + (X \ I).card := by
  exact Vega.choice_card_le G X C I D P T hC hI h

theorem c0_isDominating {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T : Finset V) (h : IsC0Output G X K I D P T) :
    IsDominating G T := by
  exact Vega.c0_isDominating G X K I D P T h

theorem c0_additive {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsDominating G C) : T.card ≤ C.card + X.card := by
  exact Vega.c0_additive G X K I D P T C h hX hC

theorem c0_guided {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T C : Finset V) (h : IsC0Output G X K I D P T)
    (hI : C ∩ X ∈ K) (hC : IsDominating G C) : T.card ≤ C.card + (X \ (C ∩ X)).card := by
  exact Vega.c0_guided G X K I D P T C h hI hC

theorem c0_forest_optimal {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hXe : X = ∅)
    (hX : X ∈ K) (hC : IsDominating G C) : T.card ≤ C.card := by
  exact Vega.c0_forest_optimal G X K I D P T C h hXe hX hC

theorem furones_additive {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T S C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C) :
    IsDominating G S ∧ S.card ≤ C.card + X.card := by
  exact Vega.furones_additive G X K I D P T S C h hX hS hle hC

theorem furones_guided {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T S C : Finset V) (h : IsC0Output G X K I D P T)
    (hI : C ∩ X ∈ K) (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C) :
    IsDominating G S ∧ S.card ≤ C.card + (X \ (C ∩ X)).card := by
  exact Vega.furones_guided G X K I D P T S C h hI hS hle hC

theorem furones_one_plus_eps {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T S C : Finset V) (ε : ℚ) (h : IsC0Output G X K I D P T)
    (hX : X ∈ K) (hle : S.card ≤ T.card) (hC : IsDominating G C)
    (hXC : (X.card : ℚ) ≤ ε * C.card) : (S.card : ℚ) ≤ (1 + ε) * C.card := by
  exact Vega.furones_one_plus_eps G X K I D P T S C ε h hX hle hC hXC

theorem furones_forest_optimal {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T S : Finset V) (h : IsC0Output G X K I D P T) (hXe : X = ∅)
    (hX : X ∈ K) (hS : IsDominating G S) (hle : S.card ≤ T.card) :
    IsDominating G S ∧ ∀ C, IsDominating G C → S.card ≤ C.card := by
  exact Vega.furones_forest_optimal G X K I D P T S h hXe hX hS hle

theorem check_sandwich {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsMinimumDominating G C) : C.card ≤ T.card ∧ T.card ≤ C.card + X.card := by
  exact Vega.check_sandwich G X K I D P T C h hX hC

theorem check_forest_exact {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hXe : X = ∅)
    (hX : X ∈ K) (hC : IsMinimumDominating G C) : T.card = C.card := by
  exact Vega.check_forest_exact G X K I D P T C h hXe hX hC

theorem check_family_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K K' : Set (Finset V)) (I D P T I' D' P' T' : Finset V) (h : IsC0Output G X K I D P T)
    (h' : IsC0Output G X K' I' D' P' T') (hK : K ⊆ K') : T'.card ≤ T.card := by
  exact Vega.check_family_le G X K K' I D P T I' D' P' T' h h' hK

theorem furones_sqrt_additive {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T S C : Finset V) (n : ℕ) (h : IsC0Output G X K I D P T)
    (hX : X ∈ K) (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C)
    (hn : X.card ≤ Nat.sqrt n) : S.card ≤ C.card + Nat.sqrt n := by
  exact Vega.furones_sqrt_additive G X K I D P T S C n h hX hS hle hC hn

theorem furones_sqrt_ratio {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T S C : Finset V) (n : ℕ) (h : IsC0Output G X K I D P T)
    (hX : X ∈ K) (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C)
    (hn : X.card ≤ Nat.sqrt n) (hs : 2 ≤ Nat.sqrt n) (hc : 2 ≤ C.card) :
    S.card ≤ Nat.sqrt n * C.card := by
  exact Vega.furones_sqrt_ratio G X K I D P T S C n h hX hS hle hC hn hs hc

theorem padded_c0_card {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (c : V)
    (I D P T : Finset V) (hp : IsPadded G X c) (hI : I = X ∨ I = ∅)
    (h : IsChoiceOutput G X I D P T) : T.card = X.card + 1 := by
  exact Vega.padded_c0_card G X c I D P T hp hI h

end Vega.Public
