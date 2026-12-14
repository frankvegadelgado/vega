module

public import Vega

public section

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
