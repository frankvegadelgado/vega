module

public import Mathlib
public import Vega.Guided
public import Vega.Costs
public import Vega.TreeDP
public import Vega.Roots

@[expose] public section

/-!
# The concrete strategy `c0` with the guided family: quality and cost together

This module states in one theorem what the strategy `c0` guarantees when its family of choices is
`guidedFamily X seeds`, from the dominating sets `seeds` of the other strategies, on a graph with
`n` vertices, `m` edges and a feedback vertex set `X`:

* the family has at most `s + 4` choices, `s` the number of seeds (`guidedFamily_card_le`);
* for every choice `I` and every set `D`, computing `near`, the pending set `P_I` and the set
  `S_I = I ∪ D ∪ P_I` from the adjacency lists takes at most `4m + 2n` steps (`buildCost_le`);
* the dynamic program on a rooted forest of `G - X` makes at most `2n + 1` calls (`dp_calls`) and
  returns the size of a minimum solution of the forest part at `I` (`dp_minimum_forest`);
* hence the `s + 4` choices take at most `(s + 4) ((4m + 2n) + (2n + 1))` steps in all;
* every output of `c0` is a dominating set of at most `|C| + |X|` vertices for every dominating
  set `C`, and of at most `|C| + |X \ (C ∩ X)|` vertices for every seed `C`
  (`c0_guidedFamily_additive`, `c0_guidedFamily_le`).

The bounds of the quality are those of `Vega.Guided`; the bounds of the cost are those of
`Vega.Costs` and `Vega.TreeDP`; the theorem puts them side by side for the same strategy.
-/

namespace Vega

/-- Quality and cost of `c0` with the guided family, for a graph with a feedback vertex set `X`. -/
theorem c0_strategy_guarantee {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V))
    (hX : ForestOutside G X) :
    (guidedFamily X seeds).card ≤ seeds.length + 4 ∧
    (∀ I D : Finset V, buildCost G X I D ≤ 4 * G.edgeFinset.card + 2 * Fintype.card V) ∧
    (∀ F : RF V, IsRooted G X F → F.calls ≤ 2 * Fintype.card V + 1) ∧
    (∀ I : Finset V, ∃ F : RF V, ∃ k : ℕ,
      (agg (fun v => decide (∃ x ∈ I, G.Adj x v)) F).2.2.1 = some k ∧
        (∃ D, IsMinForestPart G X I D ∧ D.card = k) ∧
        ∀ D', ForestPart G X I D' → k ≤ D'.card) ∧
    (guidedFamily X seeds).card *
        ((4 * G.edgeFinset.card + 2 * Fintype.card V) + (2 * Fintype.card V + 1)) ≤
      (seeds.length + 4) *
        ((4 * G.edgeFinset.card + 2 * Fintype.card V) + (2 * Fintype.card V + 1)) ∧
    (∀ I D P T : Finset V,
      IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T →
        IsDominating G T ∧ (∀ C : Finset V, IsDominating G C → T.card ≤ C.card + X.card) ∧
          ∀ C ∈ seeds, IsDominating G C → T.card ≤ C.card + (X \ (C ∩ X)).card) := by
  refine ⟨guidedFamily_card_le X seeds, fun I D => buildCost_le G X I D, ?_, ?_, ?_, ?_⟩
  · intro F hF
    have h1 := dp_calls G X F hF
    have h2 : F.verts.card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  · intro I
    exact dp_minimum_forest G X I hX (fun v => decide (∃ x ∈ I, G.Adj x v))
      (fun v => decide_eq_true_iff)
  · exact Nat.mul_le_mul_right _ (guidedFamily_card_le X seeds)
  · intro I D P T h
    exact ⟨c0_isDominating G X _ I D P T h,
      fun C hC => c0_guidedFamily_additive G X seeds I D P T C h hC,
      fun C hCs hC => c0_guidedFamily_le G X seeds I D P T C h hCs hC⟩

end Vega
