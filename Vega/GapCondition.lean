module

public import Vega.Main

@[expose] public section

namespace Vega

open Finset

/-- Fixed annotated edgeless targets. The whole vertex set is supplied as the modulator,
so its rooted complement is empty. -/
def isolatedGap (n : ℕ) : ForestGapInstance where
  problem := ⟨n, ⊥, 1⟩
  X := univ
  forest := .nil
  near := fun _ => false
  rooted := by
    refine ⟨trivial, ?_, ?_, ?_⟩
    · intro v
      simp [RF.verts]
    · intro u v h
      exact False.elim h
    · intro u v h
      exact False.elim h
  near_correct := by
    intro v
    simp

private theorem isolatedGap_yes :
    (isolatedGap 1).problem.Yes ∧ (isolatedGap 1).X.card ≤ (isolatedGap 1).problem.budget := by
  constructor
  · change ∃ C : Finset (Fin 1), IsDominating (⊥ : SimpleGraph (Fin 1)) C ∧ C.card ≤ 1
    exact ⟨univ, fun v => Or.inl (mem_univ v), by simp⟩
  · change (univ : Finset (Fin 1)).card ≤ 1
    simp

private theorem isolatedGap_no : (isolatedGap 3).problem.No := by
  intro C hC
  have hsub : (univ : Finset (Fin 3)) ⊆ C := by
    intro v _
    rcases hC v with hv | ⟨_, _, h⟩
    · exact hv
    · exact False.elim h
  have hcard := Finset.card_le_card hsub
  rw [card_univ, Fintype.card_fin] at hcard
  change 2 * 1 < C.card
  exact Nat.lt_of_lt_of_le (by decide : 2 * 1 < 3) hcard

/-- Internal reference for the exact condition. Under the usual two composition rules,
the proposed reduction exists exactly when the source gap already has a polynomial-time
decider. In the reverse direction a decider can select between fixed annotated targets. -/
theorem forestGapCondition_iff_gap_decider (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop)
    (compose : C0GapCompose PolyTimeReduction PolyTime)
    (selectFixed : ∀ A, PolyTime A →
      PolyTimeReduction (fun p => if A p then isolatedGap 1 else isolatedGap 3)) :
    ForestGapCondition PolyTimeReduction ↔
      ∃ A, PolyTime A ∧ ∀ p, (p.Yes → A p = true) ∧ (p.No → A p = false) := by
  constructor
  · rintro ⟨R, hR, hgap⟩
    refine ⟨fun p => c0GapDecide (R p), compose R hR, fun p => ⟨?_, ?_⟩⟩
    · intro hYes
      obtain ⟨hy, hx⟩ := (hgap p).1 hYes
      exact (c0GapDecide_correct (R p)).1 hy hx
    · intro hNo
      exact (c0GapDecide_correct (R p)).2 ((hgap p).2 hNo)
  · rintro ⟨A, hA, hgap⟩
    refine ⟨fun p => if A p then isolatedGap 1 else isolatedGap 3,
      selectFixed A hA, fun p => ⟨?_, ?_⟩⟩
    · intro hYes
      have heq : (if A p then isolatedGap 1 else isolatedGap 3) = isolatedGap 1 :=
        if_pos ((hgap p).1 hYes)
      exact Eq.mpr (congrArg (fun q : ForestGapInstance => q.problem.Yes ∧
        q.X.card ≤ q.problem.budget) heq) isolatedGap_yes
    · intro hNo
      simpa [(hgap p).2 hNo] using isolatedGap_no

end Vega
