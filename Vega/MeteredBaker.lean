module

public import Mathlib
public import Vega.CitedResults
public import Vega.StrategyOps
public import Vega.MeteredBfs

@[expose] public section

/-!
# The steps of `baker_tscc`

`lifted_tscc_baker_dominating_set` copies the graph, removes the isolated vertices, reduces it to
the kernel with the pendant and isolated rules, runs `baker_ptas` on the kernel with window `k = 1`
(`BAKER_EPSILON = 1`), lifts the solution and prunes it. The steps of `baker_ptas` are taken from
the cited bound of Baker (`BakerSteps`, `Vega.CitedResults`); the other passes are the operations of
`bakerOps` (`Vega.StrategyOps`), which also count, in the list, the passes of the construction of
the Baker graph, so the sum is an upper bound.
-/

namespace Vega

/-- The steps of `baker_tscc` with its validation: the list of operations of the strategy and of
`record`, and `baker_ptas` on a kernel of at most `n` vertices with window `1`, by the cited bound
of Baker. -/
theorem bakerStrategy_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (bakerSteps : ℕ → ℕ → ℕ) (c nK : ℕ)
    (hB : BakerSteps bakerSteps c) (hK : nK ≤ Fintype.card V) :
    opsSteps G (withRecord (bakerOps D) D) + bakerSteps nK 1 ≤
      26 * (Fintype.card V + 2 * G.edgeFinset.card) + c * (8 ^ 1 * 1 * Fintype.card V) := by
  have h1 := opsSteps_le_of_length G (withRecord (bakerOps D) D) 26
    (by rw [withRecord_length, bakerOps_length])
  have h2 := hB nK 1
  have h3 : c * (8 ^ 1 * 1 * nK) ≤ c * (8 ^ 1 * 1 * Fintype.card V) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK)
  exact Nat.add_le_add h1 (h2.trans h3)

end Vega
