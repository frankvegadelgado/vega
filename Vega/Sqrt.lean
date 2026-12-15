module

public import Vega.Checks

@[expose] public section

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

/-- A row of `car_sqrt.csv`: `n` vertices, `k` modulator vertices, `gamma` the optimum, and the sizes
of the outputs of `c0` and Furones. -/
structure SqrtRow where
  /-- The number of vertices of the graph. -/
  n : ℕ
  /-- The number of vertices of the modulator. -/
  k : ℕ
  /-- The optimum. -/
  gamma : ℕ
  /-- The size of the output of `c0`. -/
  c0 : ℕ
  /-- The size of the output of Furones. -/
  furones : ℕ

/-- The checks of `car_sqrt.py` on a row. -/
def SqrtRow.Holds (r : SqrtRow) : Prop :=
  r.k ≤ Nat.sqrt r.n ∧ r.gamma ≤ r.c0 ∧ r.c0 ≤ r.gamma + r.k ∧ r.furones ≤ r.c0 ∧
    r.gamma ≤ r.furones ∧
    (2 ≤ r.gamma → 2 ≤ Nat.sqrt r.n → r.furones ≤ Nat.sqrt r.n * r.gamma)

/-- The row built from `c0` and a dominating set `S` no larger than it satisfies the checks. -/
theorem sqrt_row {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S C : Finset V) (n : ℕ) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsMinimumDominating G C)
    (hn : X.card ≤ Nat.sqrt n) :
    SqrtRow.Holds ⟨n, X.card, C.card, T.card, S.card⟩ := by
  obtain ⟨s1, s2⟩ := check_sandwich G X K I D P T C h hX hC
  show X.card ≤ Nat.sqrt n ∧ C.card ≤ T.card ∧ T.card ≤ C.card + X.card ∧ S.card ≤ T.card ∧
    C.card ≤ S.card ∧ (2 ≤ C.card → 2 ≤ Nat.sqrt n → S.card ≤ Nat.sqrt n * C.card)
  exact ⟨hn, s1, s2, hle, hC.2 S hS, fun hc hs =>
    furones_sqrt_ratio G X K I D P T S C n h hX hS hle hC.1 hn hs hc⟩

/-- The padded graphs: no edge joins `X` to a vertex outside `X`, and the vertices outside `X` form a
star with centre `c` (every vertex outside `X` other than `c` is adjacent to `c`, and no two of
them are adjacent). -/
structure IsPadded {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) : Prop where
  /-- The centre of the star is not in the modulator. -/
  centre_not_mem : c ∉ X
  /-- Every vertex outside the modulator is the centre or adjacent to it. -/
  star : ∀ v, v ∉ X → v = c ∨ G.Adj c v
  /-- No edge joins the modulator to a vertex outside it. -/
  disjoint : ∀ x ∈ X, ∀ v, v ∉ X → ¬ G.Adj x v
  /-- Two vertices outside the modulator other than the centre are not adjacent. -/
  leaves : ∀ u v, u ∉ X → v ∉ X → u ≠ c → v ≠ c → ¬ G.Adj u v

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

/-- When the optimum is `2`, the set of `padded_c0_card` has ratio `(|X| + 1)/2`. -/
theorem padded_ratio {V : Type*} [DecidableEq V] (T C X : Finset V) (hT : T.card = X.card + 1) (hC : C.card = 2) :
    (T.card : ℚ) = ((X.card : ℚ) + 1) / 2 * C.card := by
  rw [hT, hC]
  push_cast
  ring

/-- Measured: on a padded row (`k = m`), `c0` returns `k + 1` vertices. -/
def SqrtRow.PaddedC0 (r : SqrtRow) : Prop := r.c0 = r.k + 1

/-- Measured: on every row given, Furones exceeds the optimum by at most one vertex. -/
def FuronesWithinOne (rows : List SqrtRow) : Prop :=
  ∀ r ∈ rows, r.furones ≤ r.gamma + 1

/-- Measured: `c0` is not optimal on at least seven tenths of the rows given. -/
def PlantedC0NotOptimal (rows : List SqrtRow) : Prop :=
  7 * rows.length ≤ 10 * (rows.filter (fun r => decide (r.gamma < r.c0))).length

/-- Measured: `t n` is the time in seconds of `c0` at size `n` and `m n` the number of edges
(`car_sqrt_time.csv`); the time per vertex and edge is at most `12` microseconds at the sizes
given. -/
def SqrtPerUnitBelow (t : ℕ → ℚ) (m : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, n ∈ ({4096, 16384, 65536, 262144} : Finset ℕ) →
    1000000 * t n / ((n : ℚ) + (m n : ℚ)) ≤ 12

end Vega
