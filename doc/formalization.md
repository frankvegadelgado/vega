# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch.

## Setting

`G` is a simple graph on a vertex type with decidable equality, `X` a finset of vertices, and sets are finsets. `IsDominating G S` says that every vertex lies in `S` or has a neighbour in `S`. `ForestOutside G X` says that the subgraph of `G` induced on the vertices outside `X` is acyclic.

## The choice at a subset `I ⊆ X` (`Vega.Modulator`)

* `Vega.ForestSol G X I D`: `D` avoids `X`; every vertex outside `X` with no neighbour in `I` lies in `D` or has a neighbour in `D`; every vertex of `X` outside `I` with no neighbour in `I` has a neighbour in `D`. `IsMinForestSol` adds that no solution is smaller. On a forest, this is what the tree dynamic program of Furones computes, with a mask of the vertices of `X` that the chosen vertices dominate.
* `Vega.IsChoice G X I D`: `I ⊆ X` and `IsMinForestSol G X I D`.
* `choice_isDominating`: `I ∪ D` is a dominating set of `G` whenever `D` is a `ForestSol`.
* `forestSol_of_dominating`: for a dominating set `C`, `C \ X` is a `ForestSol` at `I = C ∩ X`. `exists_minForestSol` gives the minimum solution; `exists_choice_of_dominating` the choice at `C ∩ X`.
* `lower_bound`: `|C ∩ X| + |D| ≤ |C|` for the minimum `D` at `I = C ∩ X`. `choice_card_le`: `|(C ∩ X) ∪ D| ≤ |C|`.

## The certified candidate `c0`, full configuration (`Vega.C0`)

* `IsC0Output G X I D T`: `(I, D)` is a choice, `T = I ∪ D`, and `|T|` is at most `|I' ∪ D'|` for every choice.
* `c0_isDominating`: the output is a dominating set. `c0_optimal`: `|T| ≤ |C|` for every dominating set `C`. `c0_eq_minimum`: `|T| = |C|` for a minimum dominating set `C`.
* `furones_optimal`: a dominating set `S` with `|S| ≤ |T|` (the Furones output is no larger than `c0`) satisfies `|S| ≤ |C|` for every dominating set `C`.

## The capped configuration (`Vega.Capped`)

* `Vega.AllSol G X D`: `D` avoids `X` and dominates every vertex outside `X` with no neighbour in `X`; `IsMinAllSol` is the minimum one; `IsAllOutput G X D T`: `T = X ∪ D` for a minimum solution.
* `allSol_of_dominating`: `C \ X` is an `AllSol`. `allOutput_isDominating`: `T` is a dominating set.
* `allOutput_additive`: `|T| ≤ |C| + |X|`. `allOutput_one_plus_eps`: `|X| ≤ ε|C|` gives `|T| ≤ (1 + ε)|C|`. `allOutput_ratio`: `|T| ≤ (1 + |X|/|C|)|C|` for `|C| > 0`.
* `furones_additive`, `furones_one_plus_eps`: a dominating set `S` with `|S| ≤ |T|` has the same bounds.

## Feedback vertex sets (`Vega.Basic`)

* `forestOutside_superset`: if `G - X` is a forest and `X ⊆ Y`, then `G - Y` is a forest.

## What is not formalized

* The tree dynamic program that computes `D`, and the running time `O(8^|X| (n + m))` of `c0` (linear for `|X| ≤ 6`).
* The computation of a feedback vertex set by removing vertices of degree at most one and a vertex of largest degree.
* The quotient by true twins, and the work budget of the implementation (a run that exhausts the budget returns a greedy dominating set).
* The hardness of the minimum dominating set on graphs with a feedback vertex set of at most `n^δ` vertices (Proposition 2 of the paper), which uses the cited inapproximability of Dinur and Steurer; the lemmas of the paper on the treewidth and on true twins.

## The steps of the strategies (`Vega.StrategySteps`, `Vega.SwapSteps`, `Vega.StrategyOps`, `Vega.Metered*`, `Vega.Linear`)

* `opsSteps_le`: a list of operations (passes over the vertices and scans of adjacency lists) takes at most its length times `n + 2m` steps. `callWork_le`: a call of the bounded swap search takes at most `310 (n + m)` steps.
* Programs with proved step bounds: `reverseDelete` (`9n + 8m`), `closedDegree` (`10n + 12m`), `maxCoverage` (`18n + 18m + 3`), `lowDegreeWitness` (`14n + 14m`), `mediumDegreeWitness` (`17n + 14m`), `ownerWitness` (`18n + 14m`), `degreeFirstForest` (`8n + 2m`), `spanningForestSteps` (`27n + 14m`), `bipartitePass` (`7n + 2m`), `fourSeeds` (`112n + 136m + 20`), `unionReprune` (`(s + 16)n + 18m + 3`) and the cascade `cascRun` (`13n + 16m + 1`, with a scan allowance of `8(n + m)`).
* `degreeFirstForest_edges` and `forestGraph_le`: the edges of the forest built by `degreeFirstForest` are edges of `G`.
* `furones_programs_linear` (`Vega.Linear`): the steps of the whole pipeline are at most `(8 (s₁ + 4) + 8 (s₂ + 4) + s + 8c + 1600)(n + m)`, with the bound of `baker_ptas` (`BakerSteps`) as a hypothesis.

## The main theorem (`Vega.Main`)

* `GapDSInstance` and `ForestGapInstance` define the source promise and the annotated target.
* `c0GapDecide_correct` proves that the whole-modulator DP trial accepts YES inputs with the promised modulator budget and rejects NO inputs. `c0GapDecide_calls` bounds its recursive calls.
* `thm_main` combines `ForestGapCondition` with the published `GapDSHard` from `Vega.CitedResults` and the running-time interpretation `C0GapCompose`. The YES budget comes from the whole-modulator bound `c0_additive`. The reduction satisfying that budget remains open.
* `Vega.forestGapCondition_iff_gap_decider` in `Vega/GapCondition.lean` proves the equivalence to a polynomial-time gap decider under the usual composition rules, using explicit annotated edgeless targets for the converse.
* `Vega.gap_maxOcc4_decidable` in `Vega/BoundedOccurrence.lean`: for monotone formulas in which every variable occurs in at most four clauses, the rule `approxGapDecide` (run the cited algorithm `FurerYu4` of ratio 1.5208 and accept exactly when its set satisfies the formula and has at most `2 b` true variables) accepts every YES instance and rejects every NO instance (`approxGapDecide_correct`), so the gap problem on these formulas has a polynomial-time decider.
* `Vega.gapDS_maxDegree_decidable` in `Vega/BoundedOccurrence.lean`: the formula `dsFormula` (`φ_G`) has the dominating sets as satisfying sets (`dsFormula_satisfies_iff`) and at most `d + 1` occurrences per variable when the maximum degree is at most `d` (`dsFormula_maxOcc`), so the Dominating Set gap problem on graphs of maximum degree at most `d` has a polynomial-time decider from an algorithm of ratio at most 2 for `(d + 1)`-Set Cover; `gapDS_maxDegree3_decidable`, `gapDS_maxDegree4_decidable` and `gapDS_maxDegree5_decidable` are the cases `d = 3, 4, 5` from `FurerYu4`, `FurerYu5` and `FurerYu6`. The exact problem stays NP-hard on planar graphs of maximum degree 3.
* `Vega.gapDS_maxDegree_harmonic_decidable` in `Vega/BoundedOccurrence.lean`: with a general factor `c` in the NO case (`GapDSInstance.NoFactor`: `γ(G) > c b`), the rule `factorGapDecide` decides the gap from an algorithm of ratio at most `c` (`factorGapDecide_correct`, `dsFactorDecide_correct`, `gapDS_maxDegree_factor_decidable`); from the cited algorithm `DuhFurer` (ratio `H_{d+1} - 1/2`) every factor `c ≥ H_{d+1} - 1/2` has a polynomial-time decider on graphs of maximum degree `d ≥ 2`, and so does the factor `d + 1` (`gapDS_maxDegree_succ_decidable`, with `harmonic_le_nat`).
* `Vega.thm_main_factor` in `Vega/Main.lean`: Theorem `thm-main` with a general factor `c` (`c0FactorDecide`, `c0FactorDecide_correct`); `GapDSHardFactor` is cited and `ForestGapConditionFactor` is the open condition. `thm_main_real` is the same with a real factor `ρ` on a class of instances (`c0RealDecide`, `ForestGapConditionOn`), and `thm_main_log` is the case of maximum degree `B` with the factor `ln B - K ln ln B` of the cited `ChlebikDegreeHard`.
* `Vega.maxDegree_oddRegular_reduction` in `Vega/RegularTriangleFree.lean` and `Vega.maxDegree_evenRegular_reduction` in `Vega/EvenRegular.lean`: every graph in which each vertex has at most `k` neighbours is mapped to a `k`-regular triangle-free graph whose domination number is shifted by a known amount (`subdivide`, then `parityFix` for odd `k ≥ 3` or `evenFix` for even `k ≥ 4`, then `regularize`; gadgets `TGadget`, `WGadget`, `HGadget`; `attach_yes_iff`, `attachP_yes_iff`, `subdivide_yes_iff`, `dbl_yes_iff`).
* `Vega.regularTF_odd_hard` and `Vega.regularTF_even_hard` in `Vega/RegularHardness.lean`: from the cited hardness `DSMaxDegree3Hard`, a polynomial-time algorithm that decides `γ(G) ≤ b` on the `k`-regular triangle-free graphs implies `P = NP` (`oddRegInstance`, `evenRegInstance`; closure of the running-time class under the reduction is a hypothesis).

## Strategy correctness and the model of Furones

* `Vega.Correct`: `prune_dominating`, `reverseDelete_dominating`, `closedDegree_dominating`, `lowDegreeWitness_dominating`, `mediumDegreeWitness_dominating` (the output of the strategy dominates the graph), with the invariants `DelInv` and `CdInv`; `maxCoverage` is in `Vega.CorrectMaxCoverage`.
* `Vega.CorrectMaxCoverage`: `maxCoverage_dominating`, from the invariants `CovR`, `CovL` and `CovBex` of the bucket queue (`popNext_inv`, `decLoop_inv`, `wLoop_inv`, `selectVertex_inv`, `coverRun_dominating`).
* `Vega.FuronesModel`: `furonesList`, `furonesAlg` (the eight strategies of `Vega.Metered*` that return a set, each proved dominating in `Vega.Correct` and `Vega.CorrectMaxCoverage`, the smallest returned; `ExtraSet` and `furonesAlgWith` add strategies given by a dominating set and a number of steps), `furonesSteps`; proved: `furonesAlg_portfolio`, `furonesAlg_dominating`, `furonesSteps_le` (`95n + 90m + 3`), `furonesSteps_bound`, `isPolyBound_affine`, `monotone_affine`, `furones_polyOf` (from the model hypothesis `FuronesRuns`).
