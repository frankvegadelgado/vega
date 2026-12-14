# Furones on almost-tree graphs

Lean 4 formalization for *Furones on almost-tree graphs* (`doc/paper.tex`). `formalization.yaml` is the machine-readable inventory; `doc/formalization.md` explains it.

## Main result

Let `X` be a feedback vertex set of a graph `G` (`G - X` is a forest) and `I ⊆ X` the part of a solution inside `X`. `Vega.ForestPart G X I D` says that `D` avoids `X` and dominates every vertex outside `X` that `I` does not dominate (`IsMinForestPart` for a smallest `D`, what the tree dynamic program of Furones computes), `Vega.IsPending G X I D P` that `P` is the set of vertices of `X` dominated by neither `I` nor `D`, and `I ∪ D ∪ P` is a dominating set of `G` (`Vega.choiceOutput_isDominating`).

The strategy `c0` of Furones 0.4.0 does not enumerate the subsets of `X`: it keeps the smallest such set over a family `K` of choices of `I` (`IsC0Output`), namely `X`, the empty set and the intersections of `X` with the sets of the other strategies. It is a dominating set (`c0_isDominating`). When `X ∈ K` it has at most `|C| + |X|` vertices for every dominating set `C` (`c0_additive`), at most `(1 + ε)|C|` when `|X| ≤ ε|C|` (`c0_one_plus_eps`, `c0_ratio`); when `C ∩ X ∈ K` at most `|C| + |X \ (C ∩ X)|` (`c0_guided`); on a forest (`X = ∅`) it is a minimum dominating set (`c0_forest_optimal`). A dominating set no larger than it, such as the output of Furones, has the same bounds (`furones_additive`, `furones_guided`, `furones_one_plus_eps`, `furones_forest_optimal`). `forestOutside_superset` states that a set containing a feedback vertex set is one.

The tree dynamic program, the running time of `c0` (`O(n + m)` for every size of `X`), the quotient by true twins, and the hardness results cited in the paper (NP-hardness and the `(1 - ε) ln n` inapproximability of the minimum dominating set, the SETH lower bound in the treewidth) are not formalized.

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
| `Challenge.lean`, `Solution.lean`, `comparator.json` | The 17 statements compared by `lake comparator` (`choiceOutput_isDominating`, `exists_choiceOutput`, `choice_card_le`, `c0_isDominating`, `c0_additive`, `c0_guided`, `c0_forest_optimal`, `furones_additive`, `furones_guided`, `furones_one_plus_eps`, `furones_forest_optimal`, `check_sandwich`, `check_forest_exact`, `check_family_le`, `furones_sqrt_additive`, `furones_sqrt_ratio` and `padded_c0_card`): `Challenge.lean` holds the definitions and proofs they need, and `Solution.lean` proves them from the modules. |
| `scripts/` | `check-lean-sources.py`, `verify-comparator.sh`. |

## Build

`lake build` (Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`).
