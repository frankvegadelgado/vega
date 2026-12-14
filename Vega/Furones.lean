module

public import Vega.C0

@[expose] public section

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
