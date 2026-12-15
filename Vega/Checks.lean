module

public import Vega.Furones

@[expose] public section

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

/-- A row of `car_almost_tree.csv`: `k` is the size of the modulator, `gamma` the optimum, and
`c0`, `guided`, `furones` the sizes of the outputs of plain `c0`, guided `c0` and Furones. -/
structure CheckRow where
  /-- The number of vertices of the planted modulator. -/
  k : ℕ
  /-- The optimum. -/
  gamma : ℕ
  /-- The size of the output of `c0` with the family `{X, ∅}`. -/
  c0 : ℕ
  /-- The size of the output of `c0` guided by the other strategies. -/
  guided : ℕ
  /-- The size of the output of Furones. -/
  furones : ℕ

/-- The checks of `car_almost_tree.py` on a row. -/
def CheckRow.Holds (r : CheckRow) : Prop :=
  r.gamma ≤ r.c0 ∧ r.c0 ≤ r.gamma + r.k ∧ (r.k = 0 → r.c0 = r.gamma) ∧
    r.guided ≤ r.c0 ∧ r.gamma ≤ r.furones ∧ r.furones ≤ r.guided

/-- The row built from plain `c0` (family `K`), guided `c0` (family `K' ⊇ K`) and a dominating set
`S` no larger than the guided output satisfies the checks. -/
theorem check_row {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K K' : Set (Finset V))
    (I D P T I' D' P' T' C S : Finset V) (h : IsC0Output G X K I D P T)
    (h' : IsC0Output G X K' I' D' P' T') (hK : K ⊆ K') (hX : X ∈ K)
    (hC : IsMinimumDominating G C) (hS : IsDominating G S) (hle : S.card ≤ T'.card) :
    CheckRow.Holds ⟨X.card, C.card, T.card, T'.card, S.card⟩ := by
  obtain ⟨s1, s2⟩ := check_sandwich G X K I D P T C h hX hC
  have g := check_family_le G X K K' I D P T I' D' P' T' h h' hK
  show C.card ≤ T.card ∧ T.card ≤ C.card + X.card ∧ (X.card = 0 → T.card = C.card) ∧
    T'.card ≤ T.card ∧ C.card ≤ S.card ∧ S.card ≤ T'.card
  exact ⟨s1, s2, fun hk => by omega, g, hC.2 S hS, hle⟩

/-- A row of `strategy_winners`: the size of a strategy and the smallest size over all strategies. -/
structure WinnersRow where
  /-- The size of the output of the strategy. -/
  size : ℕ
  /-- The smallest size over all strategies. -/
  best : ℕ

/-- The strategy attains the smallest size on at least half of the rows. -/
def BestOnHalf (rows : List WinnersRow) : Prop :=
  rows.length ≤ 2 * (rows.filter (fun r => decide (r.size = r.best))).length

end Vega
