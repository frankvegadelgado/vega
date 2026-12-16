module

public import Mathlib
public import Vega.StrategyOps
public import Vega.MeteredBaker
public import Vega.MeteredCascade
public import Vega.Metered
public import Vega.MeteredSweeps
public import Vega.MeteredBfs
public import Vega.MeteredForest
public import Vega.MeteredSeeds
public import Vega.MeteredCover
public import Vega.MeteredReprune

@[expose] public section

/-!
# The steps of the whole of Furones, over the programs

The strategies that are written as metered programs enter with the steps their program takes
(`reverseDelete`, `closedDegree`, `maxCoverage`, `lowDegreeWitness`, `mediumDegreeWitness`,
`ownerWitness`, `spanningForestSteps`, `bipartitePass`, `fourSeeds`, `unionReprune`, the cascade).
`baker_ptas` enters with the cited bound of Baker, the other passes of `baker_tscc`, the
construction of the auxiliary graph, the `record` of each candidate and the two swap searches enter
as before.
-/

namespace Vega

/-- The steps of the whole of Furones are linear in `n + m`, for every graph and every resolution
of the choices of the programs (the order inside a bucket, the guard and the kept neighbour of the
cascade, the sets of the dynamic program, the states of the swap searches).
The constant is `8 (s₁ + 4) + 8 (s₂ + 4) + s + 8 c + 1600`, for `s₁` and `s₂` seeds of the two
guided families, `s` candidates of `union_reprune` and the constant `c` of the cited bound of Baker.
-/
theorem furones_programs_linear {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (seeds₁ seeds₂ : List (Finset V))
    (D₁ D₂ : Finset V → Finset V) (D : Finset V) (pos pos₁ pos₂ : V → ℕ)
    (r₁ r₂ r₃ r₄ : RDMode) [DecidableRel (forestGraph G).Adj] (S : Finset V)
    (cands : List (Finset V))
    (bakerSteps : ℕ → ℕ → ℕ) (c nK : ℕ) (hB : BakerSteps bakerSteps c)
    (hK : nK ≤ Fintype.card V)
    (o : Oracle V) (f : ℕ) (st st' : Cas V) (b : ℕ)
    (hq : st.queue.length ≤ st.inq.card)
    (hb : st.budget ≤ 8 * (Fintype.card V + G.edgeFinset.card))
    (hr : cascRun G o f st = (st', b))
    (go₁ go₂ : Fin 4 → ℕ → Bool) (st₁ st₂ : Fin 4 → ℕ → IterState V) (fuel₁ fuel₂ : Fin 4 → ℕ) :
    (∑ I ∈ guidedFamily X seeds₁, pyChoiceSteps G X I (D₁ I)) +
      (∑ I ∈ guidedFamily X seeds₂, pyChoiceSteps G X I (D₂ I)) +
      ((reverseDelete G r₁).2 + (reverseDelete G r₂).2 + (reverseDelete G r₃).2 +
        (reverseDelete G r₄).2 + (closedDegree G).2 + (maxCoverage G).2 +
        (lowDegreeWitness G).2 + (mediumDegreeWitness G).2 +
        (ownerWitness G pos₁ OwnerMode.late).2 + (ownerWitness G pos₂ OwnerMode.early).2 +
        spanningForestSteps G (forestGraph G) S + (bipartitePass G).2 + (fourSeeds G).2 +
        (unionReprune G cands).2 + (b + Fintype.card V)) +
      (opsSteps G (withRecord (bakerOps D) D) + bakerSteps nK 1 +
        opsSteps G (auxiliaryOps D) + 19 * opsSteps G (recordOps D)) +
      auxGraphSteps G pos + callWork G go₁ st₁ fuel₁ + callWork G go₂ st₂ fuel₂ ≤
    (8 * (seeds₁.length + 4) + 8 * (seeds₂.length + 4) + cands.length + 8 * c + 1600) *
      (Fintype.card V + G.edgeFinset.card) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hc : ∀ s : ℕ, (s + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card) ≤
      8 * (s + 4) * (Fintype.card V + G.edgeFinset.card) := by
    intro s
    calc (s + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card)
        ≤ (s + 4) * (8 * (Fintype.card V + G.edgeFinset.card)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 8 * (s + 4) * (Fintype.card V + G.edgeFinset.card) := by ring
  have h1 := (pyChoiceSteps_total G X seeds₁ D₁).trans (hc seeds₁.length)
  have h2 := (pyChoiceSteps_total G X seeds₂ D₂).trans (hc seeds₂.length)
  have p1 := reverseDelete_steps_le G r₁
  have p2 := reverseDelete_steps_le G r₂
  have p3 := reverseDelete_steps_le G r₃
  have p4 := reverseDelete_steps_le G r₄
  have p5 := closedDegree_steps_le G
  have p6 := maxCoverage_steps_le G
  have p7 := lowDegreeWitness_steps_le G
  have p8 := mediumDegreeWitness_steps_le G
  have p9 := ownerWitness_steps_le G pos₁ OwnerMode.late
  have p10 := ownerWitness_steps_le G pos₂ OwnerMode.early
  have p11 := spanningForest_forest_steps_le G S
  have p12 := bipartitePass_steps_le G
  have p13 := fourSeeds_steps_le G
  have p14 := unionReprune_steps_le G cands
  have p15 := cascade_steps_le G o f st st' b hq hb hr
  have q1 := bakerStrategy_steps_le G D bakerSteps c nK hB hK
  have q2 := auxiliary_steps_le G D
  have q3 := opsSteps_le_of_length G (recordOps D) 7 (by rw [recordOps_length])
  have q4 := auxGraphSteps_le G pos
  have q5 := callWork_le G go₁ st₁ fuel₁
  have q6 := callWork_le G go₂ st₂ fuel₂
  have e : (8 * (seeds₁.length + 4) + 8 * (seeds₂.length + 4) + cands.length + 8 * c + 1600) *
      (Fintype.card V + G.edgeFinset.card) =
      8 * (seeds₁.length + 4) * (Fintype.card V + G.edgeFinset.card) +
      8 * (seeds₂.length + 4) * (Fintype.card V + G.edgeFinset.card) +
      cands.length * (Fintype.card V + G.edgeFinset.card) +
      c * (8 * (Fintype.card V + G.edgeFinset.card)) +
      1600 * (Fintype.card V + G.edgeFinset.card) := by ring
  have hu : cands.length * Fintype.card V ≤ cands.length * (Fintype.card V + G.edgeFinset.card) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hb8 : c * (8 ^ 1 * 1 * Fintype.card V) ≤ c * (8 * (Fintype.card V + G.edgeFinset.card)) := by
    apply Nat.mul_le_mul_left
    omega
  rw [e]
  omega

end Vega
