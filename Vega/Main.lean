module

public import Vega.CitedResults
public import Vega.TreeDP

@[expose] public section

/-!
# A condition for P = NP using the whole-modulator trial of Furones

The algorithmic part uses the existing tree DP at the choice that selects the entire modulator.
The open condition concerns a gap-preserving reduction, with a small supplied modulator on YES
instances. The hardness and the interpretation of polynomial-time composition are explicit inputs.
-/

namespace Vega

open Finset

/-- The reduction supplies a feedback vertex set, a rooted representation of its complement,
and the marks for adjacency to the modulator. A graph and modulator determine the latter two
objects by a forest traversal and an adjacency scan. -/
structure ForestGapInstance where
  problem : GapDSInstance
  X : Finset (Fin problem.n)
  forest : RF (Fin problem.n)
  near : Fin problem.n → Bool
  rooted : IsRooted problem.graph X forest
  near_correct : ∀ v, near v = true ↔ ∃ x ∈ X, problem.graph.Adj x v

/-- The decision rule uses the size of the whole-modulator trial of c0. -/
def c0GapDecide (p : ForestGapInstance) : Bool :=
  match (agg p.near p.forest).2.2.1 with
  | some cost => decide (p.X.card + cost ≤ 2 * p.problem.budget)
  | none => false

theorem c0GapDecide_correct (p : ForestGapInstance) :
    (p.problem.Yes → p.X.card ≤ p.problem.budget → c0GapDecide p = true) ∧
      (p.problem.No → c0GapDecide p = false) := by
  obtain ⟨cost, hcost, ⟨D, hD, hDcard⟩, hmin⟩ :=
    dp_minimum p.problem.graph p.X p.X p.forest p.near p.rooted p.near_correct
  constructor
  · rintro ⟨C, hC, hcard⟩ hX
    have hle := hmin _ (forestPart_all_of_dominating _ _ _ hC)
    have hsub : (C \ p.X).card ≤ C.card := Finset.card_le_card Finset.sdiff_subset
    have haccept : p.X.card + cost ≤ 2 * p.problem.budget := by omega
    simpa [c0GapDecide, hcost] using haccept
  · intro hNo
    have hdom : IsDominating p.problem.graph (p.X ∪ D) := by
      intro v
      by_cases hv : v ∈ p.X
      · exact Or.inl (mem_union_left _ hv)
      by_cases hnear : ∃ x ∈ p.X, p.problem.graph.Adj x v
      · obtain ⟨x, hx, hadj⟩ := hnear
        exact Or.inr ⟨x, mem_union_left _ hx, hadj⟩
      · rcases hD.1.2 v hv (fun x hx hadj => hnear ⟨x, hx, hadj⟩) with hd | ⟨x, hx, hadj⟩
        · exact Or.inl (mem_union_right _ hd)
        · exact Or.inr ⟨x, mem_union_right _ hx, hadj⟩
    have hlarge := hNo _ hdom
    have hcard : (p.X ∪ D).card ≤ p.X.card + D.card := Finset.card_union_le _ _
    have hreject : ¬ p.X.card + cost ≤ 2 * p.problem.budget := by omega
    simpa [c0GapDecide, hcost] using hreject

/-- One whole-modulator trial makes at most this many recursive DP calls. -/
theorem c0GapDecide_calls (p : ForestGapInstance) :
    p.forest.calls ≤ 2 * p.problem.n + 1 := by
  rw [dp_calls _ _ _ p.rooted]
  have h := Finset.card_le_univ p.forest.verts
  rw [Fintype.card_fin] at h
  omega

abbrev ForestGapReduction := GapDSInstance → ForestGapInstance

/-- The open condition preserves the gap from `GapDSHard` and supplies a modulator
within the new YES budget. This is the bound used by `c0GapDecide_correct`. -/
def ForestGapCondition (PolyTimeReduction : ForestGapReduction → Prop) : Prop :=
  ∃ R, PolyTimeReduction R ∧ ∀ p,
    (p.Yes → (R p).problem.Yes ∧ (R p).X.card ≤ (R p).problem.budget) ∧
    (p.No → (R p).problem.No)

/-- The running-time model is closed under composing a reduction with the metered DP
and the budget comparison. -/
def C0GapCompose (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) : Prop :=
  ∀ R, PolyTimeReduction R → PolyTime (fun p => c0GapDecide (R p))

/-- Theorem thm-main. The forest gap reduction condition implies P = NP. -/
theorem thm_main (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (hard : GapDSHard PolyTime PEqNP)
    (compose : C0GapCompose PolyTimeReduction PolyTime)
    (condition : ForestGapCondition PolyTimeReduction) : PEqNP := by
  obtain ⟨R, hR, hgap⟩ := condition
  refine hard ⟨fun p => c0GapDecide (R p), compose R hR, fun p => ⟨?_, ?_⟩⟩
  · intro hYes
    obtain ⟨hy, hx⟩ := (hgap p).1 hYes
    exact (c0GapDecide_correct (R p)).1 hy hx
  · intro hNo
    exact (c0GapDecide_correct (R p)).2 ((hgap p).2 hNo)

/-! ## The same condition with a general factor -/

/-- The decision rule with a factor `c`: accept exactly when the whole-modulator trial of c0 has
at most `c` times the budget. -/
def c0FactorDecide (c : ℕ) (p : ForestGapInstance) : Bool :=
  match (agg p.near p.forest).2.2.1 with
  | some cost => decide (p.X.card + cost ≤ c * p.problem.budget)
  | none => false

theorem c0FactorDecide_correct (c : ℕ) (p : ForestGapInstance) :
    (p.problem.Yes → p.X.card + p.problem.budget ≤ c * p.problem.budget →
        c0FactorDecide c p = true) ∧
      (p.problem.NoFactor c → c0FactorDecide c p = false) := by
  obtain ⟨cost, hcost, ⟨D, hD, hDcard⟩, hmin⟩ :=
    dp_minimum p.problem.graph p.X p.X p.forest p.near p.rooted p.near_correct
  constructor
  · rintro ⟨C, hC, hcard⟩ hX
    have hle := hmin _ (forestPart_all_of_dominating _ _ _ hC)
    have hsub : (C \ p.X).card ≤ C.card := Finset.card_le_card Finset.sdiff_subset
    have haccept : p.X.card + cost ≤ c * p.problem.budget := by
      generalize c * p.problem.budget = M at hX ⊢
      omega
    simpa [c0FactorDecide, hcost] using haccept
  · intro hNo
    have hdom : IsDominating p.problem.graph (p.X ∪ D) := by
      intro v
      by_cases hv : v ∈ p.X
      · exact Or.inl (mem_union_left _ hv)
      by_cases hnear : ∃ x ∈ p.X, p.problem.graph.Adj x v
      · obtain ⟨x, hx, hadj⟩ := hnear
        exact Or.inr ⟨x, mem_union_left _ hx, hadj⟩
      · rcases hD.1.2 v hv (fun x hx hadj => hnear ⟨x, hx, hadj⟩) with hd | ⟨x, hx, hadj⟩
        · exact Or.inl (mem_union_right _ hd)
        · exact Or.inr ⟨x, mem_union_right _ hx, hadj⟩
    have hlarge := hNo _ hdom
    have hcard : (p.X ∪ D).card ≤ p.X.card + D.card := Finset.card_union_le _ _
    have hreject : ¬ p.X.card + cost ≤ c * p.problem.budget := by
      generalize c * p.problem.budget = M at hlarge ⊢
      omega
    simpa [c0FactorDecide, hcost] using hreject

/-- The open condition with a factor `c`: the reduction preserves the gap with factor `c` and
supplies, on YES instances, a modulator `X` with `|X| + b ≤ c b` for the new budget `b`. -/
def ForestGapConditionFactor (c : ℕ) (PolyTimeReduction : ForestGapReduction → Prop) : Prop :=
  ∃ R, PolyTimeReduction R ∧ ∀ p : GapDSInstance,
    (p.Yes → (R p).problem.Yes ∧
      (R p).X.card + (R p).problem.budget ≤ c * (R p).problem.budget) ∧
    (p.NoFactor c → (R p).problem.NoFactor c)

/-- The running-time model is closed under composing a reduction with the rule
`c0FactorDecide`. -/
def C0FactorCompose (c : ℕ) (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) : Prop :=
  ∀ R, PolyTimeReduction R → PolyTime (fun p => c0FactorDecide c (R p))

/-- Theorem thm-main with a general factor `c`. The forest gap reduction condition with factor
`c` implies P = NP. -/
theorem thm_main_factor (c : ℕ) (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (hard : GapDSHardFactor PolyTime PEqNP c)
    (compose : C0FactorCompose c PolyTimeReduction PolyTime)
    (condition : ForestGapConditionFactor c PolyTimeReduction) : PEqNP := by
  obtain ⟨R, hR, hgap⟩ := condition
  refine hard ⟨fun p => c0FactorDecide c (R p), compose R hR, fun p => ⟨?_, ?_⟩⟩
  · intro hYes
    obtain ⟨hy, hx⟩ := (hgap p).1 hYes
    exact (c0FactorDecide_correct c (R p)).1 hy hx
  · intro hNo
    exact (c0FactorDecide_correct c (R p)).2 ((hgap p).2 hNo)

/-! ## A real factor on a class of instances -/

/-- The decision rule with a real factor `ρ`: accept exactly when the whole-modulator trial of
c0 has at most `⌊ρ b⌋` vertices. -/
noncomputable def c0RealDecide (ρ : ℝ) (p : ForestGapInstance) : Bool :=
  match (agg p.near p.forest).2.2.1 with
  | some cost => decide (p.X.card + cost ≤ ⌊ρ * (p.problem.budget : ℝ)⌋₊)
  | none => false

theorem c0RealDecide_correct (ρ : ℝ) (hρ : 0 ≤ ρ) (p : ForestGapInstance) :
    (p.problem.Yes → (p.X.card : ℝ) + (p.problem.budget : ℝ) ≤ ρ * (p.problem.budget : ℝ) →
        c0RealDecide ρ p = true) ∧
      (p.problem.NoReal ρ → c0RealDecide ρ p = false) := by
  obtain ⟨cost, hcost, ⟨D, hD, hDcard⟩, hmin⟩ :=
    dp_minimum p.problem.graph p.X p.X p.forest p.near p.rooted p.near_correct
  constructor
  · rintro ⟨C, hC, hcard⟩ hX
    have hle := hmin _ (forestPart_all_of_dominating _ _ _ hC)
    have hsub : (C \ p.X).card ≤ C.card := Finset.card_le_card Finset.sdiff_subset
    have hnat : p.X.card + cost ≤ p.X.card + p.problem.budget := by omega
    have hcast : ((p.X.card + cost : ℕ) : ℝ) ≤ ((p.X.card + p.problem.budget : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    have haccept : p.X.card + cost ≤ ⌊ρ * (p.problem.budget : ℝ)⌋₊ := by
      apply Nat.le_floor
      push_cast at hcast ⊢
      linarith
    simpa [c0RealDecide, hcost] using haccept
  · intro hNo
    have hdom : IsDominating p.problem.graph (p.X ∪ D) := by
      intro v
      by_cases hv : v ∈ p.X
      · exact Or.inl (mem_union_left _ hv)
      by_cases hnear : ∃ x ∈ p.X, p.problem.graph.Adj x v
      · obtain ⟨x, hx, hadj⟩ := hnear
        exact Or.inr ⟨x, mem_union_left _ hx, hadj⟩
      · rcases hD.1.2 v hv (fun x hx hadj => hnear ⟨x, hx, hadj⟩) with hd | ⟨x, hx, hadj⟩
        · exact Or.inl (mem_union_right _ hd)
        · exact Or.inr ⟨x, mem_union_right _ hx, hadj⟩
    have hlarge := hNo _ hdom
    have hcard : (p.X ∪ D).card ≤ p.X.card + D.card := Finset.card_union_le _ _
    have hnat : (p.X ∪ D).card ≤ p.X.card + cost := by omega
    have hreject : ¬ p.X.card + cost ≤ ⌊ρ * (p.problem.budget : ℝ)⌋₊ := by
      intro h
      have h1 : ((p.X.card + cost : ℕ) : ℝ) ≤ ρ * (p.problem.budget : ℝ) :=
        le_trans (Nat.cast_le.mpr h)
          (Nat.floor_le (mul_nonneg hρ (Nat.cast_nonneg p.problem.budget)))
      have h2 : (((p.X ∪ D).card : ℕ) : ℝ) ≤ ((p.X.card + cost : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      linarith
    simpa [c0RealDecide, hcost] using hreject

/-- The open condition with a real factor `ρ` on a class `S` of instances: on the instances of
`S` the reduction preserves the gap with factor `ρ` and supplies, on YES instances, a modulator
`X` with `|X| + b ≤ ρ b` for the new budget `b`. -/
def ForestGapConditionOn (S : GapDSInstance → Prop) (ρ : ℝ)
    (PolyTimeReduction : ForestGapReduction → Prop) : Prop :=
  ∃ R, PolyTimeReduction R ∧ ∀ p : GapDSInstance, S p →
    (p.Yes → (R p).problem.Yes ∧
      ((R p).X.card : ℝ) + ((R p).problem.budget : ℝ) ≤ ρ * ((R p).problem.budget : ℝ)) ∧
    (p.NoReal ρ → (R p).problem.NoReal ρ)

/-- The running-time model is closed under composing a reduction with the rule
`c0RealDecide`. -/
def C0RealCompose (ρ : ℝ) (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) : Prop :=
  ∀ R, PolyTimeReduction R → PolyTime (fun p => c0RealDecide ρ (R p))

/-- Theorem thm-main with a real factor `ρ ≥ 0` on a class `S` of instances. -/
theorem thm_main_real (S : GapDSInstance → Prop) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (PolyTimeReduction : ForestGapReduction → Prop) (PolyTime : GapDSDecider → Prop)
    (PEqNP : Prop) (hard : GapDSHardOn PolyTime PEqNP S ρ)
    (compose : C0RealCompose ρ PolyTimeReduction PolyTime)
    (condition : ForestGapConditionOn S ρ PolyTimeReduction) : PEqNP := by
  obtain ⟨R, hR, hgap⟩ := condition
  refine hard ⟨fun p => c0RealDecide ρ (R p), compose R hR, fun p hS => ⟨?_, ?_⟩⟩
  · intro hYes
    obtain ⟨hy, hx⟩ := (hgap p hS).1 hYes
    exact (c0RealDecide_correct ρ hρ (R p)).1 hy hx
  · intro hNo
    exact (c0RealDecide_correct ρ hρ (R p)).2 ((hgap p hS).2 hNo)

/-- Theorem thm-main on graphs of maximum degree `B` with the factor `ln B - K ln ln B` of the
cited hardness `ChlebikDegreeHard`: for the constants `K`, `B₀` of that result and every
`B ≥ B₀` with a non-negative factor, the forest gap reduction condition on the instances of
maximum degree at most `B` implies P = NP. -/
theorem thm_main_log (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) (PEqNP : Prop)
    (cited : ChlebikDegreeHard PolyTime PEqNP) :
    ∃ (K : ℝ) (B₀ : ℕ), 0 < K ∧ ∀ B : ℕ, B₀ ≤ B →
      0 ≤ Real.log (B : ℝ) - K * Real.log (Real.log (B : ℝ)) →
      C0RealCompose (Real.log (B : ℝ) - K * Real.log (Real.log (B : ℝ)))
        PolyTimeReduction PolyTime →
      ForestGapConditionOn
        (fun (p : GapDSInstance) => ∀ (x : Fin p.n) (T : Finset (Fin p.n)),
          (∀ v ∈ T, p.graph.Adj v x) → T.card ≤ B)
        (Real.log (B : ℝ) - K * Real.log (Real.log (B : ℝ))) PolyTimeReduction → PEqNP := by
  obtain ⟨K, B₀, hK, -, h⟩ := cited
  exact ⟨K, B₀, hK, fun (B : ℕ) hB hρ compose condition =>
    thm_main_real _ _ hρ PolyTimeReduction PolyTime PEqNP (h B hB) compose condition⟩

end Vega
