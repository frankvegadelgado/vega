module

public import Mathlib
public import Vega.Padded

@[expose] public section

/-!
# The reduction of Proposition `prop:hard`

The padded graph `G'` of the proof is the union of a graph `H` on `X` and a star with centre `c`
(`IsPadded`). The file proves

* `padded_gamma`: `γ(G') = γ_X + 1`, where `γ_X` is the least size of a subset of `X` dominating `X`;
* `padded_ratio_transfer`: a dominating set of `G'` with at most `ρ (γ_X + 1)` vertices gives a
  subset of `X` dominating `X` with at most `(2ρ - 1) γ_X` vertices;
* `hardness_size_bounds` and `hardness_log_bound`: for `n' = max(⌈m^{1/δ}⌉, m + 2)` one has
  `m ≤ n'^δ`, `n' ≤ 2 m^{1/δ}` and `δ ln(n'/2) ≤ ln m`;
* `hardness_ratio_chain`: `2ρ - 1 ≤ (1 - ε) δ ln(n'/2)` implies `2ρ - 1 ≤ (1 - ε) ln m`.

The NP-hardness of the minimum dominating set and the theorem of Dinur and Steurer are not in
Mathlib and are not formalized.
-/

namespace Vega

/-- A dominating set of a padded graph restricts to a subset of `X` that dominates `X`, and it
contains a vertex outside `X`. -/
theorem padded_restrict {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (S : Finset V)
    (hp : IsPadded G X c) (hS : IsDominating G S) :
    IsXDominating G X (S ∩ X) ∧ (S \ X).Nonempty := by
  constructor
  · refine ⟨Finset.inter_subset_right, ?_⟩
    intro x hx
    rcases hS x with h | ⟨u, hu, hadj⟩
    · exact Or.inl (Finset.mem_inter.2 ⟨h, hx⟩)
    · refine Or.inr ⟨u, Finset.mem_inter.2 ⟨hu, ?_⟩, hadj⟩
      by_contra hux
      exact hp.disjoint x hx u hux hadj.symm
  · rcases hS c with h | ⟨u, hu, hadj⟩
    · exact ⟨c, Finset.mem_sdiff.2 ⟨h, hp.centre_not_mem⟩⟩
    · refine ⟨u, Finset.mem_sdiff.2 ⟨hu, ?_⟩⟩
      intro hux
      exact hp.disjoint u hux c hp.centre_not_mem hadj

/-- On a padded graph the minimum dominating sets have `γ_X + 1` vertices; no bound on the number
of vertices is needed. -/
theorem padded_gamma {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (J : Finset V)
    (hp : IsPadded G X c) (hJ : IsMinXDominating G X J) :
    IsMinimumDominating G (insert c J) ∧ (insert c J).card = J.card + 1 := by
  have hcJ : c ∉ J := fun h => hp.centre_not_mem (hJ.1.1 h)
  have hcard : (insert c J).card = J.card + 1 := Finset.card_insert_of_notMem hcJ
  refine ⟨⟨?_, ?_⟩, hcard⟩
  · intro v
    by_cases hv : v ∈ X
    · rcases hJ.1.2 v hv with h | ⟨y, hy, hadj⟩
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inr ⟨y, Finset.mem_insert_of_mem hy, hadj⟩
    · rcases hp.star v hv with h | hadj
      · exact Or.inl (h ▸ Finset.mem_insert_self c J)
      · exact Or.inr ⟨c, Finset.mem_insert_self c J, hadj⟩
  · intro S hS
    obtain ⟨hXD, hne⟩ := padded_restrict G X c S hp hS
    have h1 := hJ.2 _ hXD
    have h2 : 0 < (S \ X).card := Finset.card_pos.2 hne
    have h3 := Finset.card_sdiff_add_card_inter S X
    omega

/-- A dominating set of a padded graph with at most `ρ (γ_X + 1)` vertices gives a subset of `X`
that dominates `X` with at most `(2ρ - 1) γ_X` vertices. -/
theorem padded_ratio_transfer {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (S J : Finset V) (ρ : ℝ)
    (hp : IsPadded G X c) (hS : IsDominating G S) (hJ : IsMinXDominating G X J)
    (hX : X.Nonempty) (hρ : 1 ≤ ρ) (hle : (S.card : ℝ) ≤ ρ * ((J.card : ℝ) + 1)) :
    IsXDominating G X (S ∩ X) ∧ ((S ∩ X).card : ℝ) ≤ (2 * ρ - 1) * (J.card : ℝ) := by
  obtain ⟨hXD, hne⟩ := padded_restrict G X c S hp hS
  have hJne : 1 ≤ J.card := by
    obtain ⟨x, hx⟩ := hX
    rcases hJ.1.2 x hx with h | ⟨y, hy, _⟩
    · exact Finset.card_pos.2 ⟨x, h⟩
    · exact Finset.card_pos.2 ⟨y, hy⟩
  have h2 : 0 < (S \ X).card := Finset.card_pos.2 hne
  have h3 : (S \ X).card + (S ∩ X).card = S.card := Finset.card_sdiff_add_card_inter S X
  refine ⟨hXD, ?_⟩
  have h4 : ((S ∩ X).card : ℝ) + 1 ≤ (S.card : ℝ) := by
    have : (S ∩ X).card + 1 ≤ S.card := by omega
    exact_mod_cast this
  have hJ1 : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJne
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) (sub_nonneg.2 hJ1)]

/-- The number of vertices `n' = max(⌈m^{1/δ}⌉, m + 2)` of the padded graph. -/
noncomputable def padSize (δ : ℝ) (m : ℕ) : ℕ :=
  max (⌈(m : ℝ) ^ (1 / δ)⌉₊) (m + 2)

/-- `m ≤ n'^δ` and `n' ≤ 2 m^{1/δ}`. -/
theorem hardness_size_bounds (δ : ℝ) (m : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 2 ≤ m) :
    (m : ℝ) ≤ (padSize δ m : ℝ) ^ δ ∧ (padSize δ m : ℝ) ≤ 2 * (m : ℝ) ^ (1 / δ) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hx0 : (0 : ℝ) ≤ (m : ℝ) ^ (1 / δ) := Real.rpow_nonneg hm0 _
  have hx1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / δ) := Real.one_le_rpow hm1 (by positivity)
  constructor
  · have hN : (m : ℝ) ^ (1 / δ) ≤ (padSize δ m : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.2 (le_max_left _ _))
    have h1 := Real.rpow_le_rpow hx0 hN hδ.le
    have h2 : ((m : ℝ) ^ (1 / δ)) ^ δ = m := by
      rw [← Real.rpow_mul hm0]
      have : 1 / δ * δ = 1 := by field_simp
      rw [this, Real.rpow_one]
    rwa [h2] at h1
  · have hmx : (m : ℝ) ≤ (m : ℝ) ^ (1 / δ) := by
      have h1 : (1 : ℝ) ≤ 1 / δ := one_le_one_div hδ hδ1
      calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (m : ℝ) ^ (1 / δ) := Real.rpow_le_rpow_of_exponent_le hm1 h1
    have hc : ((⌈(m : ℝ) ^ (1 / δ)⌉₊ : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (1 / δ) := by
      have := Nat.ceil_lt_add_one hx0
      linarith
    have hm2 : (((m + 2 : ℕ)) : ℝ) ≤ 2 * (m : ℝ) ^ (1 / δ) := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      push_cast
      linarith
    unfold padSize
    rw [Nat.cast_max]
    exact max_le hc hm2

/-- `δ ln(n'/2) ≤ ln m`. -/
theorem hardness_log_bound (δ : ℝ) (m : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 2 ≤ m) :
    δ * Real.log ((padSize δ m : ℝ) / 2) ≤ Real.log (m : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨_, hb⟩ := hardness_size_bounds δ m hδ hδ1 hm
  have hpos : (0 : ℝ) < (padSize δ m : ℝ) / 2 := by
    have : 0 < padSize δ m := lt_of_lt_of_le (by omega : 0 < m + 2) (le_max_right _ _)
    positivity
  have hle : (padSize δ m : ℝ) / 2 ≤ (m : ℝ) ^ (1 / δ) := by linarith
  have h1 := Real.log_le_log hpos hle
  rw [Real.log_rpow hm0] at h1
  calc δ * Real.log ((padSize δ m : ℝ) / 2) ≤ δ * (1 / δ * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hδ.le
    _ = Real.log (m : ℝ) := by field_simp

/-- If `2ρ - 1 ≤ (1 - ε) δ ln(n'/2)` then `2ρ - 1 ≤ (1 - ε) ln m`. -/
theorem hardness_ratio_chain (δ ε ρ : ℝ) (m : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : ε ≤ 1)
    (hm : 2 ≤ m)
    (h : 2 * ρ - 1 ≤ (1 - ε) * δ * Real.log ((padSize δ m : ℝ) / 2)) :
    2 * ρ - 1 ≤ (1 - ε) * Real.log (m : ℝ) := by
  have h1 := hardness_log_bound δ m hδ hδ1 hm
  have h2 : 0 ≤ 1 - ε := by linarith
  calc 2 * ρ - 1 ≤ (1 - ε) * δ * Real.log ((padSize δ m : ℝ) / 2) := h
    _ = (1 - ε) * (δ * Real.log ((padSize δ m : ℝ) / 2)) := by ring
    _ ≤ (1 - ε) * Real.log (m : ℝ) := mul_le_mul_of_nonneg_left h1 h2

end Vega
