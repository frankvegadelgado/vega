# Furones on almost-tree graphs

Lean 4 formalization for *Furones on almost-tree graphs* (`doc/paper.tex`). `formalization.yaml` is the machine-readable inventory; `doc/formalization.md` explains it.

## Main result

Let `X` be a feedback vertex set of a graph `G` (`G - X` is a forest) and `I ⊆ X` the part of a solution inside `X`. `Vega.ForestPart G X I D` says that `D` avoids `X` and dominates every vertex outside `X` that `I` does not dominate (`IsMinForestPart` for a smallest `D`, what the tree dynamic program of Furones computes), `Vega.IsPending G X I D P` that `P` is the set of vertices of `X` dominated by neither `I` nor `D`, and `I ∪ D ∪ P` is a dominating set of `G` (`Vega.choiceOutput_isDominating`).

The strategy `c0` of Furones 0.4.1 does not enumerate the subsets of `X`: it keeps the smallest such set over a family `K` of choices of `I` (`IsC0Output`), namely `X`, the empty set and the intersections of `X` with the sets of the other strategies. It is a dominating set (`c0_isDominating`). When `X ∈ K` it has at most `|C| + |X|` vertices for every dominating set `C` (`c0_additive`), at most `(1 + ε)|C|` when `|X| ≤ ε|C|` (`c0_one_plus_eps`, `c0_ratio`); when `C ∩ X ∈ K` at most `|C| + |X \ (C ∩ X)|` (`c0_guided`); on a forest (`X = ∅`) it is a minimum dominating set (`c0_forest_optimal`). A dominating set no larger than it, such as the output of Furones, has the same bounds (`furones_additive`, `furones_guided`, `furones_one_plus_eps`, `furones_forest_optimal`). `forestOutside_superset` states that a set containing a feedback vertex set is one.

The cost of `near`, `P_I` and `S_I` from the adjacency lists is in `Vega/Costs.lean`. `Vega/Roots.lean` proves that a rooted forest of `G - X` exists when `G - X` is acyclic, and `Vega/Hardness.lean` formalizes the reduction of the hardness proposition (the padded graph, the transfer of the ratio and the inequalities on `n'`). `Vega/Strategy.lean` states the quality and the cost of the concrete strategy `c0` with the guided family in one theorem (`c0_strategy_guarantee`). `Vega/Refined.lean` gives the bound `|T| ≤ |C| + |exposed(C ∩ X)|` and the exactness of `c0` when a minimum seed has no exposed vertex, and `Vega/PySteps.lean` bounds the steps counted by the implementation (`4n + 8m` per choice, `(s + 4)(4n + 8m)` in all). `Vega/Portfolio.lean` states what the output of the portfolio inherits from each strategy and how the steps of the strategies add up (the linear bounds of the strategies other than `c0` are hypotheses). `Vega/StrategySteps.lean`, `Vega/SwapSteps.lean`, `Vega/StrategyOps.lean` and `Vega/Metered*.lean` define the strategies as programs that count their steps and prove the bound of each (`reverseDelete`, `closedDegree`, `maxCoverage`, the witnesses, the forest, `bipartitePass`, `fourSeeds`, `unionReprune`, the cascade, the swap searches), and `Vega/Linear.lean` proves `furones_programs_linear`, the bound of the whole pipeline, with the bound of `baker_ptas` as a hypothesis. `Vega/Peeling.lean` proves that the feedback vertex set peeling returns a feedback vertex set (not its running time). `Vega/Twins.lean` formalizes the quotient by true twins, `Vega/Treewidth.lean` the elimination-ordering form of the treewidth bound, `Vega/PadGraph.lean` the padded graph on `n` vertices, and `Vega/CitedResults.lean` states as hypotheses, with references, the NP-hardness of the minimum dominating set (Garey–Johnson), the theorem of Dinur and Steurer, the closure of polynomial time under padding, the equivalence of tree decompositions and elimination orderings (Bodlaender 1998), the expected linear time of a program with a given number of steps (Cormen et al.; Cook–Reckhow), the `O(3^tw n)` algorithm with its SETH lower bound (Lokshtanov–Marx–Saurabh) and the 2-approximation (Koutis–Włodarczyk–Zehavi); from them it proves the two claims of the hardness proposition, `treewidth_decomposition`, `buildCost_expected` and `dp_expected`. The proofs of the cited results, and the running times as such, are not formalized (only the numbers of steps are).

`Vega/Main.lean` proves `thm_main` (Theorem `thm-main` in the paper). Assume a polynomial-time reduction of the NP-hard Dominating Set gap to graphs with supplied feedback vertex sets. On YES inputs, the target optimum and the size of its feedback vertex set must both fit the target budget. On NO inputs the target optimum must exceed twice the budget. The existing whole-modulator trial of `c0` decides the resulting promise by comparing its size to twice the budget.

The Lean theorem proves the decision rule and its DP call bound. `Vega/CitedResults.lean` records the published gap hardness. The YES budget follows from the whole-modulator bound in `Vega.c0_additive`. `Vega/GapCondition.lean` proves that the additional reduction condition is equivalent to having a polynomial-time source-gap decider under the usual composition rules. In the ordinary polynomial-time model this is equivalent to `P = NP`. The Prove2.me workflow targets the conditional theorem.

The earlier vertex-cover reduction is in `Vega/CoverReduction.lean`. The [cover-graph counterexample](doc/cover-ratio.md) shows why its approximation hypothesis fails for the eight-strategy model.

## References

* F. Vega, *An Approximate Solution to the Minimum Dominating Set Problem: The Furones Algorithm*, Preprints.org, `doi:10.20944/preprints202504.0522.v8`; Python package `furones` 0.4.0, <https://github.com/frankvegadelgado/furones>.
* I. Dinur and D. Steurer, *Analytical approach to parallel repetition*, STOC 2014, 624–633.
* D. Lokshtanov, D. Marx and S. Saurabh, *Known algorithms on graphs of bounded treewidth are probably optimal*, SODA 2011, 777–789.
* I. Koutis, M. Włodarczyk and M. Zehavi, *Sidestepping Barriers for Dominating Set in Parameterized Complexity*, arXiv:2309.15645.
* M. R. Garey and D. S. Johnson, *Computers and Intractability*, W. H. Freeman, 1979.

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex` | The manuscript. |
| `doc/biblio.bib` | References. |
| `doc/formalization.md` | What Lean proves, what is cited, what is not formalized. |
| `formalization.yaml` | Module inventory. |
| `Vega/` | Lean 4 modules `Basic`, `Modulator`, `C0`, `Furones`. |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | The 34 statements compared by `lake comparator` (`Challenge.lean` against `Solution.lean`) are `choiceOutput_isDominating`, `choice_card_le`, `c0_additive`, `c0_guided`, `furones_one_plus_eps`, `furones_sqrt_additive`, `guidedFamily_card_le`, `guidedFamily_cost`, `c0_guidedFamily_le`, `padded_choice_card`, `padded_guided_card`, `padded_c0_exact`, `padded_c0_seeds`, `padded_optimum`, `padded_guided_sandwich`, `padded_seeds_lower`, `c0_strategy_guarantee`, `c0_forest_optimal`, `furones_forest_optimal`, `c0_ratio`, `c0_guidedFamily_additive`, `furones_guidedFamily_le`, `furones_sqrt_ratio`, `padded_c0_lower`, `check_sandwich`, `c0_guidedFamily_exposed`, `c0_guidedFamily_exact`, `pyChoiceSteps_total`, `portfolio_exposed`, `portfolio_exact`, `portfolio_steps_linear`, `dp_minimum`, `dp_calls` and `furones_programs_linear`. |
| `scripts/` | `check-lean-sources.py`, `verify-comparator.sh`. |

## Build

`lake build` (Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`).
