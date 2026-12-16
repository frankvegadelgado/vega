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

end Vega
