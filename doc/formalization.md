# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch.

## Setting

`G` is a simple graph on a vertex type with decidable equality, `X` a finset of vertices, and sets are finsets. `IsDominating G S` says that every vertex lies in `S` or has a neighbour in `S`. `ForestOutside G X` says that the subgraph of `G` induced on the vertices outside `X` is acyclic.

## The choice at a set `I ⊆ X` (`Vega.Modulator`)

* `Vega.ForestPart G X I D`: `D` avoids `X`, and every vertex outside `X` with no neighbour in `I` lies in `D` or has a neighbour in `D`. `IsMinForestPart` adds that no solution is smaller. On a forest, this is what the tree dynamic program of Furones computes.
* `Vega.IsPending G X I D P`: `P` is the set of vertices of `X` outside `I` with no neighbour in `I` and none in `D`.
* `Vega.IsChoiceOutput G X I D P T`: `I ⊆ X`, `D` is a minimum solution, `P` is the pending set and `T = I ∪ D ∪ P`.
* `choiceOutput_isDominating`: `T` is a dominating set of `G`.
* `forestPart_of_dominating`: for a dominating set `C`, `C \ X` is a `ForestPart` at `I = C ∩ X`; `forestPart_all_of_dominating`: it is one at `I = X`. `exists_choiceOutput` gives the set of a choice as soon as a solution exists.
* `pending_card_le`: `|P| ≤ |X \ I|`. `choice_card_le`: at `I = C ∩ X`, `|T| ≤ |C| + |X \ I|`. `choice_all_card_le`: at `I = X`, `|T| ≤ |C| + |X|`.

## The strategy `c0` (`Vega.C0`)

* `IsC0Output G X K I D P T`: `I ∈ K`, `(I, D, P, T)` is a choice, and `|T|` is at most `|T'|` for the set `T'` of every choice `I' ∈ K`. The family `K` is arbitrary; in Furones it holds `X`, the empty set and the intersections of `X` with the sets of the other strategies, so the subsets of `X` are not enumerated.
* `c0_isDominating`: the output is a dominating set.
* `c0_additive`: when `X ∈ K`, `|T| ≤ |C| + |X|` for every dominating set `C`. `c0_one_plus_eps`: `|X| ≤ ε|C|` gives `|T| ≤ (1 + ε)|C|`. `c0_ratio`: `|T| ≤ (1 + |X|/|C|)|C|` for `|C| > 0`.
* `c0_guided`: when `C ∩ X ∈ K`, `|T| ≤ |C| + |X \ (C ∩ X)|`.
* `c0_forest_optimal`: when `X = ∅`, `|T| ≤ |C|` for every dominating set `C`, so `T` is a minimum dominating set.

## The Furones output (`Vega.Furones`)

* `furones_additive`, `furones_guided`, `furones_one_plus_eps`, `furones_forest_optimal`: a dominating set `S` with `|S| ≤ |T|` (the Furones output is no larger than `c0`) has the same bounds.

The 33 statements compared by `lake comparator` (`Challenge.lean` against `Solution.lean`) are `choiceOutput_isDominating`, `choice_card_le`, `c0_additive`, `c0_guided`, `furones_one_plus_eps`, `furones_sqrt_additive`, `guidedFamily_card_le`, `guidedFamily_cost`, `c0_guidedFamily_le`, `padded_choice_card`, `padded_guided_card`, `padded_c0_exact`, `padded_c0_seeds`, `padded_optimum`, `padded_guided_sandwich`, `padded_seeds_lower`, `c0_strategy_guarantee`, `c0_forest_optimal`, `furones_forest_optimal`, `c0_ratio`, `c0_guidedFamily_additive`, `furones_guidedFamily_le`, `furones_sqrt_ratio`, `padded_c0_lower`, `check_sandwich`, `c0_guidedFamily_exposed`, `c0_guidedFamily_exact`, `pyChoiceSteps_total`, `portfolio_exposed`, `portfolio_exact`, `portfolio_steps_linear`, `dp_minimum` and `dp_calls`.

## Checks of the car scripts (`Vega.Checks`, among the 33 compared statements only where listed below)

* `check_sandwich`: when `X ∈ K` and `C` is a minimum dominating set, `|C| ≤ |T| ≤ |C| + |X|`. `check_forest_exact`: when `X = ∅`, `|T| = |C|`. `check_family_le`: `K ⊆ K'` gives `|T'| ≤ |T|`. `check_row`: the checks of `car_almost_tree.py` (`CheckRow.Holds`) hold on the row built from plain `c0`, guided `c0` and a dominating set no larger than the guided output.
* `BestOnHalf`: a strategy attains the smallest size on at least half of the rows of the table of `run_strategy_winners.py`.

## A modulator of `⌊√n⌋` vertices (`Vega.Sqrt`, among the 33 compared statements only where listed below)

* `furones_sqrt_additive`: `|X| ≤ ⌊√n⌋` gives `|S| ≤ |C| + ⌊√n⌋`. `furones_sqrt_ratio`: `|S| ≤ ⌊√n⌋ |C|` when `|C| ≥ 2` and `⌊√n⌋ ≥ 2`. `sqrt_row`: the checks of `car_sqrt.py` (`SqrtRow.Holds`) hold on every row.
* `IsPadded`, `padded_c0_card`, `padded_ratio`: on a padded graph, `c0` for `I = X` and `I = ∅` returns `|X| + 1` vertices, ratio `(|X| + 1)/2` when the optimum is `2`.
* `SqrtRow.PaddedC0`, `FuronesWithinOne`, `PlantedC0NotOptimal`, `SqrtPerUnitBelow`: the measured results of `car_sqrt.py` and `car_sqrt_time.py`, stated as propositions about rows and not proved.

## Feedback vertex sets (`Vega.Basic`)

* `forestOutside_superset`: if `G - X` is a forest and `X ⊆ Y`, then `G - Y` is a forest.

## What is not formalized

* The running time of `c0`, `O(n + m)` for every size of `X`, with hash tables in expected time.
* The running time of the peeling (expected `O(n + m)` with hash tables); its correctness is in `Vega.Peeling`.
* The proofs of the NP-hardness of the minimum dominating set, of the theorem of Dinur and Steurer, of the SETH lower bound, of the algorithms of Lokshtanov–Marx–Saurabh and of Koutis–Włodarczyk–Zehavi, and of the equivalence of tree decompositions and elimination orderings: all are hypotheses in `Vega.CitedResults` (`DominatingSetNPHard`, `DinurSteurer`, `PaddingClosed`, `TreewidthEquivalence`, `ExpectedLinearTime`, `ThreePowTwUpper`, `SETHLowerBound`, `TwoApprox`).
* Running times as such: only the numbers of steps are proved; with `ExpectedLinearTime` they give `buildCost_expected` and `dp_expected`.

## Twins, treewidth, padded graphs, cited results

* `Vega.Twins`: `twin_lift`, `twin_down`, `twin_gamma`, `twin_forest` for the quotient by true twins.
* `Vega.Treewidth`: `eliminate`, `ElimOK`, `elim_small`, `forestOutside_eliminate`, `elim_forest`, `treewidth_of_forestOutside`.
* `Vega.PadGraph`: `padGraph`, `padX`, `padCentre`, `padGraph_padded`, `padded_forestOutside`, `pad_dominating`, `restrict_dominating`.
* `Vega.CitedResults`: the cited results as hypotheses, `reduceAlg`, `hardness_exact`, `hardness_approx`, `HasTreeDecomposition`, `treewidth_decomposition`, `buildCost_expected`, `dp_expected`.
* `Vega.Padded`: `padded_seeds_lower`: when every seed contains `X`, every output of `c0` has `|X| + 1` vertices on a padded graph whose optimum is `|J| + 1`.

## The cost of the choices on padded graphs (`Vega.Padded`)

* `padded_centre_forestPart`, `padded_forestPart_card`: the centre is a solution of the forest part at every `I`, and a minimum solution has one vertex. `padded_choice_card`: `|S_I| = |I| + 1 + |P_I|`. `padded_guided_card`: at `I = C ∩ X` for a dominating set `C`, `|S_I| = |C ∩ X| + 1`.
* `padded_c0_exact`: the output of `c0` is `S_I` for the choice `I` it keeps and has at most `|J| + 1 + |P_J|` vertices for every `J ∈ K`. `padded_c0_lower`: it has at least `r + 1` vertices when every choice costs at least `r`. `padded_c0_seeds`: for the family of `X`, `∅` and the sets `C ∩ X` of the seeds, it has `1 + min(|X|, |C ∩ X|)` vertices.
* `IsXDominating`, `IsMinXDominating`, `padded_optimum`: for `n ≥ 2|X| + 2`, `{c} ∪ J` is a minimum dominating set for a smallest set `J ⊆ X` that dominates `X`. `padded_guided_sandwich`: when `C ∩ X ∈ K`, `|J| + 1 ≤ |T| ≤ |C ∩ X| + 1`.

## The family of choices (`Vega.Guided`)

* `seedUnion`, `seedMajority`, `seedChoices`, `guidedFamily`: the family `K` of `c0` for the dominating sets of other strategies. `guidedFamily_card_le`: `|K| ≤ s + 4`. `guidedFamily_cost`: `|K| (n + m) ≤ (s + 4)(n + m)`.
* `X_mem_guidedFamily`, `empty_mem_guidedFamily`, `inter_mem_guidedFamily`: `X`, `∅` and every `C ∩ X` are in `K`. `c0_guidedFamily_additive`, `c0_guidedFamily_le`, `furones_guidedFamily_le`: the bounds of `c0` and of a set no larger than it for this family.

## The tree dynamic program (`Vega.TreeDP`)

* `RF`: a rooted forest, `RF.cons r cs rest` being the tree with root `r` and children `cs` followed by the trees `rest`. `RF.verts`, `RF.roots`, `RF.size`, `RF.calls`, `RF.Distinct`, `RF.cnt`, `RF.Par` (parent of), `RF.Ok near F D p` (every vertex is dominated by `near`, itself, its parent or a child; the parent of the roots is in `D` when `p`).
* `agg near F`: the program, returning `(A, B, C, E)` with `none` for `∞`; `step` computes `f₀, f₁, f₂`, `min(f₀,f₁)`, `min(f₀,f₁,f₂)` of a tree from the values of its children. `E` is the fold `E(t, T) = min(f₀(t) + C(T), f₁(t) + E(T))`.
* `agg_correct`: for a distinct forest, `A`, `B`, `C`, `E` are the minimum sizes of the sets `D ⊆ F.verts` with `PA` (`Ok … True`), `PB` (`Ok … False` and no root in `D`), `PC` (`Ok … False`), `PE` (`Ok … False` and a root in `D`).
* `IsRooted G X F`, `forestPart_iff`: a set `D ⊆ F.verts` is a solution of the forest part at `I` exactly when `F.Ok near D False`, with `near v ↔ ∃ x ∈ I, G.Adj x v`. `dp_minimum`: the value `C` is the size of a minimum solution (`IsMinForestPart`) and is at most the size of every solution. `dp_calls`: `F.calls = 2 |F.verts| + 1`; `RF.cnt_eq_card`, `RF.calls_eq`, `RF.size_eq_card` are the counting lemmas.

## Adjacency-list costs (`Vega.Costs`)

`markNear`, `mem_markNear`, `pendingOf`, `pendingOf_isPending`, `scanCost`, `scanCost_le` (at most `2m` entries read), `buildCost_le` (`near`, `P_I`, `S_I` in at most `4m + 2n` steps).

## The rooted forest (`Vega.Roots`)

* `acyclic_edges_lt`, `exists_degree_le_one`, `exists_leaf`: a finite acyclic graph on a nonempty vertex set has at most `n - 1` edges, hence a vertex with at most one neighbour.
* `RF.attach`, `RF.attach_spec`, `RF.attach_of_not_mem`, `RF.roots_attach`: attaching a vertex under a vertex of a rooted forest.
* `exists_rooted_on`, `exists_rooted`: if `G - X` is acyclic there is `F` with `IsRooted G X F`. `dp_minimum_forest` (the public `dp_minimum`): the dynamic program computes the minimum of the forest part for every graph with a feedback vertex set `X`.

## The hardness reduction (`Vega.Hardness`)

* `padded_restrict`, `padded_gamma`: on a padded graph a dominating set restricts to a subset of `X` dominating `X` and contains a vertex outside `X`; the minimum dominating sets have `γ_X + 1` vertices.
* `padded_ratio_transfer`: `|S| ≤ ρ(γ_X + 1)` and `ρ ≥ 1` give `|S ∩ X| ≤ (2ρ - 1) γ_X`.
* `padSize`, `hardness_size_bounds`, `hardness_log_bound`, `hardness_ratio_chain`: for `n' = max(⌈m^{1/δ}⌉, m + 2)`, `m ≤ n'^δ`, `n' ≤ 2 m^{1/δ}`, `δ ln(n'/2) ≤ ln m`, and `2ρ - 1 ≤ (1 - ε) δ ln(n'/2)` implies `2ρ - 1 ≤ (1 - ε) ln m`.

## The peeling (`Vega.Peeling`)

* `delSet S Z`: `S` without the vertices of `Z`. `PeelOK Z S`: `S` is reduced to the empty graph by `leaf`, `suppress`, `fresh` (a parallel edge as a path through a new vertex) and `cut` (a vertex of `Z`) steps.
* `acyclic_pendant`, `acyclic_leaf`, `acyclic_of_suppress`, `acyclic_of_fresh`, `acyclic_suppress_Z`: each step preserves acyclicity outside `Z`. `peel_acyclic`: if `PeelOK Z S` then `delSet S Z` is acyclic.
* `forestOutside_of_peel`: if the peeling of `G` succeeds with the removed vertices in `X`, then `ForestOutside G X`.

## The concrete strategy (`Vega.Strategy`)

* `c0_strategy_guarantee`: for the family `guidedFamily X seeds` of `c0` on a graph with `n` vertices, `m` edges and a feedback vertex set `X`: the family has at most `s + 4` choices; building `near`, `P_I` and `S_I` takes at most `4m + 2n` steps for every choice; the dynamic program makes at most `2n + 1` calls and returns the size of a minimum solution of the forest part; the choices take at most `(s + 4)((4m + 2n) + (2n + 1))` steps in all; every output is a dominating set of at most `|C| + |X|` vertices for every dominating set `C` and at most `|C| + |X \ (C ∩ X)|` vertices for every seed `C`. Theorem `thm:strategy` of the paper.

## An instance-sensitive bound and the steps of the implementation (`Vega.Refined`, `Vega.PySteps`)

* `exposed G X J`: the vertices of `X` outside `J` with no neighbour in `J`. `exposed_card_le`: it has at most `|X \ J|` vertices; `pending_subset_exposed`: the pending set at `J` is inside it.
* `choice_card_le_exposed`, `c0_exposed`, `c0_guidedFamily_exposed`: `|T| ≤ |C| + |exposed G X (C ∩ X)|` for every seed `C`, a bound never larger than `|C| + |X \ (C ∩ X)|`.
* `c0_guidedFamily_exact`, `furones_guidedFamily_exact`: when a seed `C` is a minimum dominating set and every vertex of `X` is in `C` or adjacent to `C ∩ X`, the output has exactly `γ(G)` vertices, whatever the size of `X`.
* `pyChoiceSteps`: the steps counted by `_solve_choice` of `furones/almost_tree.py` (vertices visited and adjacency entries read, pass by pass). `pyChoiceSteps_le`: at most `4n + 8m` for `I ⊆ X`; `guidedFamily_subset`; `pyChoiceSteps_total`: at most `(s + 4)(4n + 8m)` for the whole family. The implementation reports `steps` and `step_bound` in `info`, and `car/car_steps.py` checks `steps ≤ step_bound`, `trials ≤ s + 4` and the bounds above on almost-tree graphs.
* Not covered: the one-time construction of the indexed graph and of the rooted forest (`O(n + m)`), the running time of the other strategies, and wall-clock time.

## The portfolio (`Vega.Portfolio`)

* `IsPortfolioOutput G cs S`: `S` is a smallest member of the list `cs` of dominating sets. `portfolio_dominating`, `portfolio_le_each`: the output is dominating and no larger than the set of any strategy.
* `portfolio_exposed`, `portfolio_exact`: if `c0` with the guided family is in the portfolio, the output satisfies `|S| ≤ |C| + |exposed G X (C ∩ X)|` for every seed `C`, and is a minimum dominating set when a minimum seed has no exposed vertex.
* `portfolio_steps_linear`: if `c0` takes at most `(s + 4)(4n + 8m)` steps and each other strategy `i` at most `a_i (n + m)`, the portfolio takes at most `(8 (s + 4) + Σ a_i)(n + m)` steps. The bounds `a_i` are hypotheses, not proved: the implementation counts the adjacency accesses of every strategy (`furones/steps.py`, `find_dominating_set(..., count_steps=True)`, `info['steps']`) and `car/car_portfolio_steps.py` reports them. The count covers the accesses through `G[v]`, `G.adj[v]`, `G.neighbors(v)` and `iter(G)`; the reads made by networkx functions on the internal dictionaries are not counted.
* Not proved: the linear bounds of the strategies other than `c0` (Baker's algorithm on the planar kernel, the spanning-forest DP, the greedy sweeps, the improvement phase), and wall-clock time.
