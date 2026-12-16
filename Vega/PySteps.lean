module

public import Mathlib
public import Vega.Guided
public import Vega.Costs
public import Vega.Refined

@[expose] public section

/-!
# The steps of the implementation

`pyChoiceSteps G X I D` is the number of elementary steps that `_solve_choice` of
`furones/almost_tree.py` counts for the choice `I`, with `D` the set of the vertices of the forest
chosen by its dynamic program: a step is a vertex visited or an adjacency entry read. The terms
follow the passes of the function in order:

* `I.card + scanCost G I`: `near` is set on `I` and on its neighbours;
* `X.card + scanCost G (non-near vertices of X)`: the loop that computes `gain`;
* `n - |X|` three times: the dynamic program, the choice of the states and the reconstruction,
  each over the vertices of the forest;
* `I.card + scanCost G I` and `scanCost G D`: the reconstruction marks the neighbours of `I` and
  of the chosen vertices of the forest;
* `X.card`: the last loop over the modulator.

The Python function adds the same quantities to `info['steps']`, and `car/car_steps.py` checks
that the counts do not exceed the bounds proved here (`pyChoiceSteps_le`, `pyChoiceSteps_total`).
-/

namespace Vega

open Finset

/-- The steps counted by `_solve_choice` for the choice `I`. -/
def pyChoiceSteps {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X I D : Finset V) : ℕ :=
  (I.card + scanCost G I) +
    (X.card + scanCost G (X.filter (fun x => x ∉ I ∧ x ∉ markNear G I))) +
    (Fintype.card V - X.card) + (Fintype.card V - X.card) +
    (I.card + scanCost G I) + (Fintype.card V - X.card) + scanCost G D + X.card

/-- One choice takes at most `4n + 8m` steps. -/
theorem pyChoiceSteps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X I D : Finset V) (hI : I ⊆ X) :
    pyChoiceSteps G X I D ≤ 4 * Fintype.card V + 8 * G.edgeFinset.card := by
  have h1 := scanCost_le G I
  have h2 := scanCost_le G (X.filter (fun x => x ∉ I ∧ x ∉ markNear G I))
  have h3 := scanCost_le G D
  have h4 : I.card ≤ X.card := card_le_card hI
  have h5 : X.card ≤ Fintype.card V := card_le_univ X
  unfold pyChoiceSteps
  omega

/-- Every choice of the guided family is a subset of the modulator. -/
theorem guidedFamily_subset {V : Type*} [DecidableEq V] (X : Finset V) (seeds : List (Finset V))
    (I : Finset V) (hI : I ∈ guidedFamily X seeds) : I ⊆ X := by
  unfold guidedFamily at hI
  simp only [mem_insert] at hI
  rcases hI with rfl | rfl | rfl | rfl | hI
  · exact Subset.refl _
  · exact empty_subset _
  · exact inter_subset_right
  · exact filter_subset _ _
  · unfold seedChoices at hI
    obtain ⟨C, -, rfl⟩ := mem_image.1 hI
    exact inter_subset_right

/-- The `|K| ≤ s + 4` choices of the guided family take at most `(s + 4)(4n + 8m)` steps in all,
whatever the sets `D I` chosen by the dynamic program. -/
theorem pyChoiceSteps_total {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (D : Finset V → Finset V) :
    ∑ I ∈ guidedFamily X seeds, pyChoiceSteps G X I (D I) ≤
      (seeds.length + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card) := by
  calc ∑ I ∈ guidedFamily X seeds, pyChoiceSteps G X I (D I)
      ≤ (guidedFamily X seeds).card • (4 * Fintype.card V + 8 * G.edgeFinset.card) :=
        sum_le_card_nsmul _ _ _
          (fun I hI => pyChoiceSteps_le G X I (D I) (guidedFamily_subset X seeds I hI))
    _ = (guidedFamily X seeds).card * (4 * Fintype.card V + 8 * G.edgeFinset.card) :=
        smul_eq_mul _ _
    _ ≤ (seeds.length + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card) :=
        Nat.mul_le_mul_right _ (guidedFamily_card_le X seeds)

end Vega
