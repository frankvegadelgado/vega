module

public import Mathlib
public import Vega.Refined
public import Vega.PySteps

@[expose] public section

/-!
# The portfolio: quality and steps of the output of Furones

Furones runs a list `cs` of strategies and returns the smallest of the dominating sets they
produce (`IsPortfolioOutput`). Two things follow for every strategy at once, and are proved here
without looking inside the other strategies:

* the output is a dominating set, no larger than the set of each strategy; so every guarantee of
  one strategy holds for the output, in particular the bounds of `c0`
  (`portfolio_exposed`, `portfolio_exact`);
* the steps of the whole run are the sum of the steps of the strategies, and are linear in
  `n + m` as soon as each strategy has a linear bound (`portfolio_steps_linear`), with the bound
  `(s + 4)(4n + 8m)` proved in `Vega.PySteps` for `c0`.

The linear bounds of the other strategies are hypotheses of `portfolio_steps_linear`: they are
measured on the implementation, which counts the reads of the graph made by each strategy
(`furones/steps.py`, `car/car_portfolio_steps.py`), and are not proved here. `Vega.StrategySteps`
proves them from the operations that a strategy makes (`portfolio_steps_proved`).
-/

namespace Vega

open Finset

/-- `S` is the smallest of the dominating sets of the list `cs`. -/
def IsPortfolioOutput {V : Type*} [DecidableEq V] (G : SimpleGraph V) (cs : List (Finset V))
    (S : Finset V) : Prop :=
  S ∈ cs ∧ (∀ C ∈ cs, IsDominating G C) ∧ ∀ C ∈ cs, S.card ≤ C.card

/-- The output of the portfolio is a dominating set. -/
theorem portfolio_dominating {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (cs : List (Finset V)) (S : Finset V) (h : IsPortfolioOutput G cs S) : IsDominating G S :=
  h.2.1 S h.1

/-- The output is no larger than the set of any strategy of the portfolio. -/
theorem portfolio_le_each {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (cs : List (Finset V)) (S C : Finset V) (h : IsPortfolioOutput G cs S) (hC : C ∈ cs) :
    S.card ≤ C.card :=
  h.2.2 C hC

/-- If `c0` with the guided family is in the portfolio, the output has at most
`|C| + |exposed G X (C ∩ X)|` vertices for every seed `C`. -/
theorem portfolio_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (seeds : List (Finset V)) (I D P T C S : Finset V) (cs : List (Finset V))
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hT : T ∈ cs) (hS : IsPortfolioOutput G cs S) (hCs : C ∈ seeds) (hC : IsDominating G C) :
    IsDominating G S ∧ S.card ≤ C.card + (exposed G X (C ∩ X)).card :=
  ⟨portfolio_dominating G cs S hS,
    (portfolio_le_each G cs S T hS hT).trans
      (c0_guidedFamily_exposed G X seeds I D P T C h hCs hC)⟩

/-- If `c0` with the guided family is in the portfolio, a seed `C` is a minimum dominating set and
no vertex of `X` is exposed to `C ∩ X`, the output is a minimum dominating set. -/
theorem portfolio_exact {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (seeds : List (Finset V)) (I D P T C S : Finset V) (cs : List (Finset V))
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hT : T ∈ cs) (hS : IsPortfolioOutput G cs S) (hCs : C ∈ seeds)
    (hC : IsMinimumDominating G C) (hX : ∀ x ∈ X, x ∈ C ∩ X ∨ ∃ y ∈ C ∩ X, G.Adj y x) :
    S.card = C.card := by
  have h1 := portfolio_le_each G cs S T hS hT
  have h2 := c0_guidedFamily_exact G X seeds I D P T C h hCs hC hX
  have h3 : C.card ≤ S.card := hC.2 S (portfolio_dominating G cs S hS)
  omega

/-- The steps of the portfolio are linear in `n + m`: if `c0` takes at most `(s + 4)(4n + 8m)`
steps and each other strategy `i` of the finite set `S` takes at most `c i * (n + m)`, the total is
at most `(8 (s + 4) + ∑ c i) (n + m)`. -/
theorem portfolio_steps_linear {ι : Type*} (S : Finset ι) (steps c : ι → ℕ)
    (n m s c0 : ℕ) (h0 : c0 ≤ (s + 4) * (4 * n + 8 * m))
    (h : ∀ i ∈ S, steps i ≤ c i * (n + m)) :
    c0 + ∑ i ∈ S, steps i ≤ (8 * (s + 4) + ∑ i ∈ S, c i) * (n + m) := by
  have h1 : ∑ i ∈ S, steps i ≤ ∑ i ∈ S, c i * (n + m) := sum_le_sum h
  have h2 : ∑ i ∈ S, c i * (n + m) = (∑ i ∈ S, c i) * (n + m) := (sum_mul S c (n + m)).symm
  have h3 : c0 ≤ 8 * (s + 4) * (n + m) := by
    refine h0.trans ?_
    calc (s + 4) * (4 * n + 8 * m) ≤ (s + 4) * (8 * (n + m)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 8 * (s + 4) * (n + m) := by ring
  have h4 := add_le_add h3 (h1.trans h2.le)
  rw [← add_mul] at h4
  exact h4

end Vega
