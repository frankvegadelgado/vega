module

public import Mathlib
public import Vega.CoverBuild
public import Vega.Linear
public import Vega.Correct
public import Vega.CorrectCover

@[expose] public section

/-!
# Furones as a Lean algorithm, and the main theorem for it

`Vega.CoverReduction` states `thm_cover_ratio` for an arbitrary algorithm `F` that returns the output of a portfolio.
This module defines the algorithm: `furonesAlg` runs the strategies that `Vega.Metered*` write as
programs that return a set (`reverseDelete` in its four modes, `closedDegree`, `maxCoverage`,
`lowDegreeWitness` and `mediumDegreeWitness`) and returns the smallest of the eight sets. The eight
sets are dominating sets by `Vega.Correct` and `Vega.CorrectCover`.

The strategies that are not written here as programs that return a set (`c0` with the guided
family, the swap searches, the pendant and isolated cascade and `baker_tscc`) enter through
`ExtraSet`: a strategy given by a dominating set for each graph and a number of steps.
`furonesAlgWith` returns the smallest of the eight sets and of the sets of a list of such
strategies, and every statement below holds for every list.

Proved here, with no hypothesis:

* `furonesAlg_portfolio`, `furonesAlgWith_portfolio`: for every graph the output is the output of a
  portfolio, so it is a dominating set no larger than the set of each strategy;
* `furonesSteps_le`, `furonesSteps_bound`: the steps of the program are at most `95 n + 90 m + 3`,
  at most `95 (n + n ^ 2) + 3` on a graph on `n` vertices, from the step bounds of the strategies;
  `furonesStepsWith_bound` adds the steps of the extra strategies;
* `furones_polyOf`, `furonesWith_polyOf`: the algorithm is polynomial-time, from the hypothesis
  `FuronesRuns` (`FuronesRunsWith`) that a program whose metered steps are at most `T n` runs in `T`;
* `thm_main_furones`, `thm_main_furones_with`: `thm_cover_ratio` for the algorithm, in which the only
  hypotheses besides the cited `VertexCoverHard`, `CoverCompose` and `FuronesRuns` are the
  condition on the ratio on the cover graphs.
-/

namespace Vega

open Finset

open scoped Classical in
/-- The eight sets that the strategies of the model return. -/
noncomputable def furonesList {n : ℕ} (G : SimpleGraph (Fin n)) : List (Finset (Fin n)) :=
  [(reverseDelete G RDMode.input).1, (reverseDelete G RDMode.reverseInput).1,
    (reverseDelete G RDMode.highDegree).1, (reverseDelete G RDMode.lowDegree).1,
    (closedDegree G).1, (maxCoverage G).1,
    (lowDegreeWitness G).1, (mediumDegreeWitness G).1]

theorem furonesList_ne {n : ℕ} (G : SimpleGraph (Fin n)) : furonesList G ≠ [] := by
  unfold furonesList
  simp

open scoped Classical in
theorem furonesList_dominating {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ C ∈ furonesList G, IsDominating G C := by
  intro C hC
  unfold furonesList at hC
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hC
  rcases hC with h | h | h | h | h | h | h | h <;> rw [h]
  · exact reverseDelete_dominating G _
  · exact reverseDelete_dominating G _
  · exact reverseDelete_dominating G _
  · exact reverseDelete_dominating G _
  · exact closedDegree_dominating G
  · exact maxCoverage_dominating G
  · exact lowDegreeWitness_dominating G
  · exact mediumDegreeWitness_dominating G

/-- A nonempty list has a smallest member. -/
theorem exists_smallest {V : Type*} [DecidableEq V] (l : List (Finset V)) (h : l ≠ []) :
    ∃ S ∈ l, ∀ C ∈ l, S.card ≤ C.card := by
  classical
  have hne : l.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l h
    exact ⟨a, List.mem_toFinset.2 ha⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image l.toFinset Finset.card hne
  exact ⟨S, List.mem_toFinset.1 hS, fun C hC => hmin C (List.mem_toFinset.2 hC)⟩

/-- Furones: the smallest of the sets of the strategies. -/
noncomputable def furonesAlg : DSAlg := fun _ G =>
  Classical.choose (exists_smallest (furonesList G) (furonesList_ne G))

theorem furonesAlg_portfolio (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsPortfolioOutput G (furonesList G) (furonesAlg n G) := by
  have h := Classical.choose_spec (exists_smallest (furonesList G) (furonesList_ne G))
  exact ⟨h.1, furonesList_dominating G, h.2⟩

theorem furonesAlg_dominating (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsDominating G (furonesAlg n G) :=
  portfolio_dominating G (furonesList G) (furonesAlg n G) (furonesAlg_portfolio n G)

open scoped Classical in
/-- The steps of the program: the eight strategies. -/
noncomputable def furonesSteps {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (reverseDelete G RDMode.input).2 + (reverseDelete G RDMode.reverseInput).2 +
    (reverseDelete G RDMode.highDegree).2 + (reverseDelete G RDMode.lowDegree).2 +
    (closedDegree G).2 + (maxCoverage G).2 + (lowDegreeWitness G).2 +
    (mediumDegreeWitness G).2

open scoped Classical in
/-- The steps of Furones are at most `95 n + 90 m + 3`. -/
theorem furonesSteps_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesSteps G ≤ 95 * n + 90 * G.edgeFinset.card + 3 := by
  have h1 := reverseDelete_steps_le G RDMode.input
  have h2 := reverseDelete_steps_le G RDMode.reverseInput
  have h3 := reverseDelete_steps_le G RDMode.highDegree
  have h4 := reverseDelete_steps_le G RDMode.lowDegree
  have h5 := closedDegree_steps_le G
  have h6 := maxCoverage_steps_le G
  have h7 := lowDegreeWitness_steps_le G
  have h8 := mediumDegreeWitness_steps_le G
  rw [Fintype.card_fin] at h1 h2 h3 h4 h5 h6 h7 h8
  unfold furonesSteps
  omega

open scoped Classical in
/-- The steps of Furones on a graph on `n` vertices are at most `95 (n + n ^ 2) + 3`. -/
theorem furonesSteps_bound {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesSteps G ≤ 95 * (n + n * n) + 3 := by
  have h1 := furonesSteps_le G
  have h2 := edgeFinset_card_le G
  omega

/-- A bound `a (n + n ^ 2) + b` is a nondecreasing polynomial bound. -/
theorem isPolyBound_affine (a b : ℕ) : IsPolyBound (fun n => a * (n + n * n) + b) := by
  refine ⟨2, a + b, fun n => ?_⟩
  show a * (n + n * n) + b ≤ (a + b) * (n + 1) ^ 2
  have h1 : a * (n + n * n) ≤ a * (n + 1) ^ 2 := Nat.mul_le_mul_left a (by nlinarith)
  have h2 : b ≤ b * (n + 1) ^ 2 := Nat.le_mul_of_pos_right b (by positivity)
  calc a * (n + n * n) + b ≤ a * (n + 1) ^ 2 + b * (n + 1) ^ 2 := Nat.add_le_add h1 h2
    _ = (a + b) * (n + 1) ^ 2 := by ring

theorem monotone_affine (a b : ℕ) : Monotone (fun n : ℕ => a * (n + n * n) + b) := by
  intro x y hxy
  show a * (x + x * x) + b ≤ a * (y + y * y) + b
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left a (Nat.add_le_add hxy (Nat.mul_le_mul hxy hxy))) b

open scoped Classical in
/-- Cited (model of running time): the program `furonesAlg`, whose metered steps are
`furonesSteps`, runs in `T` when `furonesSteps G ≤ T n` on every graph on `n` vertices. -/
def FuronesRuns (RunsIn : DSAlg → (ℕ → ℕ) → Prop) : Prop :=
  ∀ T : ℕ → ℕ, (∀ (n : ℕ) (G : SimpleGraph (Fin n)), furonesSteps G ≤ T n) →
    RunsIn furonesAlg T

/-- Furones is polynomial-time. -/
theorem furones_polyOf (RunsIn : DSAlg → (ℕ → ℕ) → Prop) (h : FuronesRuns RunsIn) :
    PolyOf RunsIn furonesAlg :=
  ⟨fun n => 95 * (n + n * n) + 3, monotone_affine 95 3, isPolyBound_affine 95 3,
    h _ (fun n G => furonesSteps_bound G)⟩

/-- Main theorem for the algorithm `furonesAlg`: if from some number of vertices on its output on
the cover graphs has at most `2 - ε` times the vertices of every dominating set, then `P = NP`. -/
theorem thm_main_furones (RunsIn : DSAlg → (ℕ → ℕ) → Prop)
    (RunsInVC : VCAlg → (ℕ → ℕ) → Prop) (PEqNP : Prop)
    (hVC : VertexCoverHard (PolyOf RunsInVC) PEqNP) (hcl : CoverCompose RunsIn RunsInVC)
    (hF : FuronesRuns RunsIn)
    (hratio : ∃ ε : ℝ, 0 < ε ∧ ∃ m0 : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)), m0 ≤ m →
      IsCoverGraph H → ∀ D : Finset (Fin m), IsDominating H D →
        ((furonesAlg m H).card : ℝ) ≤ (2 - ε) * D.card) :
    PEqNP :=
  thm_main_timed RunsIn RunsInVC PEqNP hVC hcl furonesAlg (furones_polyOf RunsIn hF)
    (fun n G => ⟨furonesList G, furonesAlg_portfolio n G⟩) hratio

/-- A strategy of the portfolio given by what is proved of it: a dominating set and a number of
steps for each graph. The strategies `c0` with the guided family, the swap searches, the cascade
and `baker_tscc` enter the model in this form. -/
structure ExtraSet where
  out : ∀ n : ℕ, SimpleGraph (Fin n) → Finset (Fin n)
  steps : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ
  dom : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDominating G (out n G)

open scoped Classical in
/-- The sets of the eight strategies and of the extra strategies. -/
noncomputable def furonesListWith (ex : List ExtraSet) {n : ℕ} (G : SimpleGraph (Fin n)) :
    List (Finset (Fin n)) :=
  furonesList G ++ ex.map (fun E => E.out n G)

theorem furonesListWith_ne (ex : List ExtraSet) {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesListWith ex G ≠ [] := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (furonesList_ne G)
  exact List.ne_nil_of_mem (List.mem_append.mpr (Or.inl ha))

theorem furonesListWith_dominating (ex : List ExtraSet) {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ C ∈ furonesListWith ex G, IsDominating G C := by
  intro C hC
  unfold furonesListWith at hC
  rcases List.mem_append.mp hC with h | h
  · exact furonesList_dominating G C h
  · obtain ⟨E, _, hE⟩ := List.mem_map.mp h
    rw [← hE]
    exact E.dom n G

/-- Furones with the extra strategies: the smallest of the sets of the eight strategies and of the
extra strategies. -/
noncomputable def furonesAlgWith (ex : List ExtraSet) : DSAlg := fun _ G =>
  Classical.choose (exists_smallest (furonesListWith ex G) (furonesListWith_ne ex G))

theorem furonesAlgWith_portfolio (ex : List ExtraSet) (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsPortfolioOutput G (furonesListWith ex G) (furonesAlgWith ex n G) := by
  have h := Classical.choose_spec
    (exists_smallest (furonesListWith ex G) (furonesListWith_ne ex G))
  exact ⟨h.1, furonesListWith_dominating ex G, h.2⟩

theorem furonesAlgWith_dominating (ex : List ExtraSet) (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsDominating G (furonesAlgWith ex n G) :=
  portfolio_dominating G (furonesListWith ex G) (furonesAlgWith ex n G)
    (furonesAlgWith_portfolio ex n G)

theorem extraSteps_sum_le (n : ℕ) (G : SimpleGraph (Fin n)) (B : ℕ) :
    ∀ ex : List ExtraSet, (∀ E ∈ ex, E.steps n G ≤ B) →
      (ex.map (fun E => E.steps n G)).sum ≤ ex.length * B := by
  intro ex
  induction ex with
  | nil =>
    intro _
    simp
  | cons E ex ih =>
    intro h
    have h1 : E.steps n G ≤ B := h E (by simp)
    have h2 := ih (fun F hF => h F (List.mem_cons_of_mem _ hF))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h3 : (ex.length + 1) * B = ex.length * B + B := by ring
    omega

open scoped Classical in
/-- The steps of the program with the extra strategies. -/
noncomputable def furonesStepsWith (ex : List ExtraSet) {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  furonesSteps G + (ex.map (fun E => E.steps n G)).sum

open scoped Classical in
/-- If each extra strategy takes at most `c (n + n ^ 2) + d` steps, the program takes at most
`(95 + s c)(n + n ^ 2) + 3 + s d` steps, for `s` extra strategies. -/
theorem furonesStepsWith_bound (ex : List ExtraSet) (c d : ℕ)
    (hex : ∀ E ∈ ex, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), E.steps n G ≤ c * (n + n * n) + d)
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesStepsWith ex G ≤ (95 + ex.length * c) * (n + n * n) + (3 + ex.length * d) := by
  have h1 := furonesSteps_bound G
  have h2 := extraSteps_sum_le n G (c * (n + n * n) + d) ex (fun E hE => hex E hE n G)
  unfold furonesStepsWith
  calc furonesSteps G + (ex.map (fun E => E.steps n G)).sum
      ≤ (95 * (n + n * n) + 3) + ex.length * (c * (n + n * n) + d) := Nat.add_le_add h1 h2
    _ = (95 + ex.length * c) * (n + n * n) + (3 + ex.length * d) := by ring

open scoped Classical in
/-- Cited (model of running time), with the extra strategies. -/
def FuronesRunsWith (ex : List ExtraSet) (RunsIn : DSAlg → (ℕ → ℕ) → Prop) : Prop :=
  ∀ T : ℕ → ℕ, (∀ (n : ℕ) (G : SimpleGraph (Fin n)), furonesStepsWith ex G ≤ T n) →
    RunsIn (furonesAlgWith ex) T

/-- Furones with the extra strategies is polynomial-time when each of them takes polynomially many
steps. -/
theorem furonesWith_polyOf (RunsIn : DSAlg → (ℕ → ℕ) → Prop) (ex : List ExtraSet) (c d : ℕ)
    (hex : ∀ E ∈ ex, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), E.steps n G ≤ c * (n + n * n) + d)
    (h : FuronesRunsWith ex RunsIn) : PolyOf RunsIn (furonesAlgWith ex) :=
  ⟨fun n => (95 + ex.length * c) * (n + n * n) + (3 + ex.length * d),
    monotone_affine _ _, isPolyBound_affine _ _,
    h _ (fun n G => furonesStepsWith_bound ex c d hex G)⟩

/-- Main theorem for Furones with the extra strategies. -/
theorem thm_main_furones_with (RunsIn : DSAlg → (ℕ → ℕ) → Prop)
    (RunsInVC : VCAlg → (ℕ → ℕ) → Prop) (PEqNP : Prop)
    (hVC : VertexCoverHard (PolyOf RunsInVC) PEqNP) (hcl : CoverCompose RunsIn RunsInVC)
    (ex : List ExtraSet) (c d : ℕ)
    (hex : ∀ E ∈ ex, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), E.steps n G ≤ c * (n + n * n) + d)
    (hF : FuronesRunsWith ex RunsIn)
    (hratio : ∃ ε : ℝ, 0 < ε ∧ ∃ m0 : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)), m0 ≤ m →
      IsCoverGraph H → ∀ D : Finset (Fin m), IsDominating H D →
        ((furonesAlgWith ex m H).card : ℝ) ≤ (2 - ε) * D.card) :
    PEqNP :=
  thm_main_timed RunsIn RunsInVC PEqNP hVC hcl (furonesAlgWith ex)
    (furonesWith_polyOf RunsIn ex c d hex hF)
    (fun n G => ⟨furonesListWith ex G, furonesAlgWith_portfolio ex n G⟩) hratio

end Vega
