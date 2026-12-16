module

public import Mathlib
public import Vega.CoverReduction
public import Vega.FuronesModel

@[expose] public section

/-!
# A matching certifies the ratio, and Furones is no larger than each strategy

Every matching of a graph `G` is no larger than every vertex cover of `G`
(`matching_card_le_cover`), hence no larger than every dominating set of the cover graph of `G`
(`matching_card_le_dominating`). So a set `S` with `|S| ≤ c |M|` for a matching `M` has
`|S| ≤ c |D|` for every dominating set `D` of the cover graph (`ratio_of_matching`); no optimum is
needed to certify a ratio. `furonesAlg_le_maxCoverage` and `furonesAlg_le_each` state that the
output of Furones is no larger than the set of each of its strategies, in particular the greedy
`maxCoverage`.
-/

namespace Vega

/-- `M` is a matching of `G`: a set of edges of `G`, no two of which share an end. -/
def IsMatchingSet {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f

/-- A vertex cover contains an end of every edge. -/
theorem exists_end_in_cover {V : Type*} (G : SimpleGraph V) (C : Finset V)
    (hC : IsVertexCover G C) : ∀ e : Sym2 V, e ∈ G.edgeSet → ∃ a, a ∈ C ∧ a ∈ e := by
  intro e
  refine Sym2.ind ?_ e
  intro a b hab
  rcases hC a b ((SimpleGraph.mem_edgeSet G).1 hab) with h | h
  · exact ⟨a, h, Sym2.mem_mk_left a b⟩
  · exact ⟨b, h, Sym2.mem_mk_right a b⟩

/-- An end of `e` in `C`, when there is one. -/
noncomputable def endIn {V : Type*} (C : Finset V) (e : Sym2 V) : V :=
  open scoped Classical in
  if h : ∃ a, a ∈ C ∧ a ∈ e then Classical.choose h else endOf e

theorem endIn_spec {V : Type*} (C : Finset V) (e : Sym2 V) (h : ∃ a, a ∈ C ∧ a ∈ e) :
    endIn C e ∈ C ∧ endIn C e ∈ e := by
  classical
  unfold endIn
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- Every matching of `G` has at most as many edges as every vertex cover of `G` has vertices. -/
theorem matching_card_le_cover {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : IsMatchingSet G M) (C : Finset V) (hC : IsVertexCover G C) : M.card ≤ C.card := by
  have hf : ∀ e ∈ M, endIn C e ∈ C ∧ endIn C e ∈ e := fun e he =>
    endIn_spec C e (exists_end_in_cover G C hC e (hM.1 e he))
  refine Finset.card_le_card_of_injOn (endIn C) (fun e he => (hf e he).1) ?_
  intro e he e' he' hee
  exact hM.2 e he e' he' (endIn C e) (hf e he).2 (by rw [hee]; exact (hf e' he').2)

/-- Every matching of `G` has at most as many edges as every dominating set of the cover graph
of `G` has vertices. -/
theorem matching_card_le_dominating {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M) (D : Finset (V ⊕ G.edgeSet))
    (hD : IsDominating (coverGraph G) D) : M.card ≤ D.card :=
  (matching_card_le_cover G M hM (toCover G D) (toCover_isVertexCover G D hD)).trans
    (toCover_card G D)

/-- A set `S` with `|S| ≤ c |M|` for a matching `M` of `G` has at most `c` times the vertices of
every dominating set of the cover graph of `G`. -/
theorem ratio_of_matching {V : Type*} [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : IsMatchingSet G M) (S : Finset (V ⊕ G.edgeSet)) (c : ℝ) (hc : 0 ≤ c)
    (hS : (S.card : ℝ) ≤ c * M.card) :
    ∀ D : Finset (V ⊕ G.edgeSet), IsDominating (coverGraph G) D → (S.card : ℝ) ≤ c * D.card := by
  intro D hD
  exact hS.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.2 (matching_card_le_dominating G M hM D hD)) hc)

/-- The output of Furones is no larger than the set of each strategy of the model. -/
theorem furonesAlg_le_each (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∀ C ∈ furonesList G, (furonesAlg n G).card ≤ C.card :=
  (furonesAlg_portfolio n G).2.2

open scoped Classical in
/-- The output of Furones is no larger than the greedy `maxCoverage`. -/
theorem furonesAlg_le_maxCoverage (n : ℕ) (G : SimpleGraph (Fin n)) :
    (furonesAlg n G).card ≤ (maxCoverage G).1.card := by
  apply furonesAlg_le_each
  unfold furonesList
  simp

end Vega
