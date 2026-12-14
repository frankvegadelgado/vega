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

The 17 statements compared by `lake comparator` are `choiceOutput_isDominating`, `exists_choiceOutput`, `choice_card_le`, `c0_isDominating`, `c0_additive`, `c0_guided`, `c0_forest_optimal`, `furones_additive`, `furones_guided`, `furones_one_plus_eps`, `furones_forest_optimal`, `check_sandwich`, `check_forest_exact`, `check_family_le`, `furones_sqrt_additive`, `furones_sqrt_ratio` and `padded_c0_card`.

## Checks of the car scripts (`Vega.Checks`, among the 17 compared statements only where listed below)

* `check_sandwich`: when `X ∈ K` and `C` is a minimum dominating set, `|C| ≤ |T| ≤ |C| + |X|`. `check_forest_exact`: when `X = ∅`, `|T| = |C|`. `check_family_le`: `K ⊆ K'` gives `|T'| ≤ |T|`. `check_row`: the checks of `car_almost_tree.py` (`CheckRow.Holds`) hold on the row built from plain `c0`, guided `c0` and a dominating set no larger than the guided output.
* `BestOnHalf`: a strategy attains the smallest size on at least half of the rows of the table of `run_strategy_winners.py`.

## A modulator of `⌊√n⌋` vertices (`Vega.Sqrt`, among the 17 compared statements only where listed below)

* `furones_sqrt_additive`: `|X| ≤ ⌊√n⌋` gives `|S| ≤ |C| + ⌊√n⌋`. `furones_sqrt_ratio`: `|S| ≤ ⌊√n⌋ |C|` when `|C| ≥ 2` and `⌊√n⌋ ≥ 2`. `sqrt_row`: the checks of `car_sqrt.py` (`SqrtRow.Holds`) hold on every row.
* `IsPadded`, `padded_c0_card`, `padded_ratio`: on a padded graph, `c0` for `I = X` and `I = ∅` returns `|X| + 1` vertices, ratio `(|X| + 1)/2` when the optimum is `2`.
* `SqrtRow.PaddedC0`, `FuronesWithinOne`, `PlantedC0NotOptimal`, `SqrtPerUnitBelow`: the measured results of `car_sqrt.py` and `car_sqrt_time.py`, stated as propositions about rows and not proved.

## Feedback vertex sets (`Vega.Basic`)

* `forestOutside_superset`: if `G - X` is a forest and `X ⊆ Y`, then `G - Y` is a forest.

## What is not formalized

* The tree dynamic program that computes `D`, and the running time of `c0`, `O(n + m)` for every size of `X`.
* The computation of a feedback vertex set by reducing and peeling.
* The quotient by true twins.
* The hardness of the minimum dominating set on graphs with a feedback vertex set of at most `n^δ` vertices (Proposition 2 of the paper), which uses the cited inapproximability of Dinur and Steurer; the lemmas of the paper on the treewidth and on true twins.
