module

public import Vega

public section

/-!
## The statements compared by the comparator

Each theorem below restates, with explicit binders, a theorem of the modules above; the label
named in its comment is the statement of the paper (`doc/paper.tex`) that it formalizes.
-/

namespace Vega.Public

open Vega

/-- Lemma `lem:dp` (last claim): the set `S_I = I ∪ D_I ∪ P_I` built for a choice `I ⊆ X` is a dominating set of `G`. -/
theorem choiceOutput_isDominating {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (X I D P T : Finset V) (h : IsChoiceOutput G X I D P T) : IsDominating G T := by
  exact Vega.choiceOutput_isDominating G X I D P T h

/-- Proof of Theorem `thm:additive`, item 3: for a dominating set `C` and `I = C ∩ X`, the set of the choice has at most `|C| + |X \ I|` vertices. -/
theorem choice_card_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X C I D P T : Finset V)
    (hC : IsDominating G C) (hI : I = C ∩ X) (h : IsChoiceOutput G X I D P T) :
    T.card ≤ C.card + (X \ I).card := by
  exact Vega.choice_card_le G X C I D P T hC hI h

/-- Theorem `thm:additive`, item 2: when `X` is in the family `K`, the output of `c0` has at most `|C| + |X|` vertices, for every dominating set `C`. -/
theorem c0_additive {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsDominating G C) : T.card ≤ C.card + X.card := by
  exact Vega.c0_additive G X K I D P T C h hX hC

/-- Theorem `thm:additive`, item 3: when `C ∩ X` is in the family `K`, the output of `c0` has at most `|C| + |X \ C|` vertices. -/
theorem c0_guided {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T C : Finset V) (h : IsC0Output G X K I D P T)
    (hI : C ∩ X ∈ K) (hC : IsDominating G C) : T.card ≤ C.card + (X \ (C ∩ X)).card := by
  exact Vega.c0_guided G X K I D P T C h hI hC

/-- Theorem `thm:additive`, item 2 and its last claim: a dominating set `S` no larger than the output `T` of `c0` satisfies `|S| ≤ (1 + ε) |C|` whenever `|X| ≤ ε |C|`. -/
theorem furones_one_plus_eps {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T S C : Finset V) (ε : ℚ) (h : IsC0Output G X K I D P T)
    (hX : X ∈ K) (hle : S.card ≤ T.card) (hC : IsDominating G C)
    (hXC : (X.card : ℚ) ≤ ε * C.card) : (S.card : ℚ) ≤ (1 + ε) * C.card := by
  exact Vega.furones_one_plus_eps G X K I D P T S C ε h hX hle hC hXC

/-- Theorem `thm:sqrtfurones`: with `|X| ≤ ⌊√n⌋`, a dominating set no larger than the output of `c0` has at most `|C| + ⌊√n⌋` vertices, for every dominating set `C`. -/
theorem furones_sqrt_additive {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T S C : Finset V) (n : ℕ) (h : IsC0Output G X K I D P T)
    (hX : X ∈ K) (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C)
    (hn : X.card ≤ Nat.sqrt n) : S.card ≤ C.card + Nat.sqrt n := by
  exact Vega.furones_sqrt_additive G X K I D P T S C n h hX hS hle hC hn

/-- Corollary `cor:guided`: the family of choices built from `s` dominating sets of other strategies has at most `s + 4` choices. -/
theorem guidedFamily_card_le {V : Type*} [DecidableEq V]
    (X : Finset V) (seeds : List (Finset V)) :
    (guidedFamily X seeds).card ≤ seeds.length + 4 := by
  exact Vega.guidedFamily_card_le X seeds

/-- Corollary `cor:guided`: the `|K|` computations of `c0`, each of `n + m` steps, take at most `(s + 4)(n + m)` steps in all. -/
theorem guidedFamily_cost {V : Type*} [DecidableEq V]
    (X : Finset V) (seeds : List (Finset V)) (n m : ℕ) :
    (guidedFamily X seeds).card * (n + m) ≤ (seeds.length + 4) * (n + m) := by
  exact Vega.guidedFamily_cost X seeds n m

/-- Corollary `cor:guided`: with the family of the seeds, the output of `c0` has at most `|C| + |X \ (C ∩ X)|` vertices for every seed `C` that is a dominating set. -/
theorem c0_guidedFamily_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hC : IsDominating G C) :
    T.card ≤ C.card + (X \ (C ∩ X)).card := by
  exact Vega.c0_guidedFamily_le G X seeds I D P T C h hCs hC

/-- Theorem `thm:paddedcost`, item 1: on a padded graph the set built for the choice `I` has `|I| + 1 + |P_I|` vertices. -/
theorem padded_choice_card {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (I D P T : Finset V) (hp : IsPadded G X c)
    (h : IsChoiceOutput G X I D P T) : T.card = I.card + 1 + P.card := by
  exact Vega.padded_choice_card G X c I D P T hp h

/-- Theorem `thm:paddedcost`, item 2: for `I = C ∩ X` with `C` a dominating set, the pending set is empty and the set built has `|C ∩ X| + 1` vertices. -/
theorem padded_guided_card {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (C D P T : Finset V) (hp : IsPadded G X c)
    (hC : IsDominating G C) (h : IsChoiceOutput G X (C ∩ X) D P T) :
    T.card = (C ∩ X).card + 1 := by
  exact Vega.padded_guided_card G X c C D P T hp hC h

/-- Theorem `thm:paddedcost`, item 4: on a padded graph the output of `c0` has `|I| + 1 + |P_I|` vertices for the choice `I` it keeps and at most `|J| + 1 + |P_J|` for every choice `J` of the family. -/
theorem padded_c0_exact {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (K : Set (Finset V)) (I D P T : Finset V)
    (hp : IsPadded G X c) (h : IsC0Output G X K I D P T) :
    T.card = I.card + 1 + P.card ∧
      ∀ J ∈ K, ∀ D' P' T', IsChoiceOutput G X J D' P' T' → T.card ≤ J.card + 1 + P'.card := by
  exact Vega.padded_c0_exact G X c K I D P T hp h

/-- Theorem `thm:paddedcost`, item 4: for the family `X`, `∅` and the sets `C ∩ X` of the seeds, the output of `c0` has `|X| + 1` or `|C ∩ X| + 1` vertices for one of the seeds, and at most these numbers for all of them. -/
theorem padded_c0_seeds {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (seeds : List (Finset V)) (K : Set (Finset V))
    (I D P T : Finset V) (hp : IsPadded G X c) (hseed : ∀ C ∈ seeds, IsDominating G C)
    (hK : ∀ J ∈ K, J = X ∨ J = ∅ ∨ ∃ C ∈ seeds, J = C ∩ X) (hXK : X ∈ K)
    (hCK : ∀ C ∈ seeds, C ∩ X ∈ K) (h : IsC0Output G X K I D P T) :
    (T.card = X.card + 1 ∨ ∃ C ∈ seeds, T.card = (C ∩ X).card + 1) ∧
      T.card ≤ X.card + 1 ∧ ∀ C ∈ seeds, T.card ≤ (C ∩ X).card + 1 := by
  exact Vega.padded_c0_seeds G X c seeds K I D P T hp hseed hK hXK hCK h

/-- Theorem `thm:paddedcost`, item 3: on a padded graph with `n ≥ 2|X| + 2` vertices the optimum is `γ_X + 1`, attained by the centre and a smallest subset of `X` that dominates `X`. -/
theorem padded_optimum {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (J : Finset V) (hp : IsPadded G X c)
    (hn : 2 * X.card + 2 ≤ Fintype.card V) (hJ : IsMinXDominating G X J) :
    IsMinimumDominating G (insert c J) ∧ (insert c J).card = J.card + 1 := by
  exact Vega.padded_optimum G X c J hp hn hJ

/-- Theorem `thm:paddedcost`, item 5: when `C ∩ X` is in the family for a dominating set `C`, the output of `c0` has at least `γ_X + 1` and at most `|C ∩ X| + 1` vertices. -/
theorem padded_guided_sandwich {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (J : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (hp : IsPadded G X c) (hn : 2 * X.card + 2 ≤ Fintype.card V)
    (hJ : IsMinXDominating G X J) (h : IsC0Output G X K I D P T) (hC : IsDominating G C)
    (hCK : C ∩ X ∈ K) : J.card + 1 ≤ T.card ∧ T.card ≤ (C ∩ X).card + 1 := by
  exact Vega.padded_guided_sandwich G X c J K I D P T C hp hn hJ h hC hCK

/-- Theorem `thm:paddedcost`, item 6 (a lower bound for the guided family): on a padded graph with `n ≥ 2|X| + 2` vertices, when every seed contains `X` and every choice of the family is `X`, `∅` or `C ∩ X` for a seed `C`, every output of `c0` has exactly `|X| + 1` vertices, while the optimum has `γ_X + 1`: the ratio is `(|X| + 1) / (γ_X + 1)`. -/
theorem padded_seeds_lower {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (J : Finset V) (seeds : List (Finset V))
    (K : Set (Finset V)) (I D P T : Finset V) (hp : IsPadded G X c)
    (hn : 2 * X.card + 2 ≤ Fintype.card V) (hJ : IsMinXDominating G X J)
    (hXC : ∀ C ∈ seeds, X ⊆ C)
    (hK : ∀ L ∈ K, L = X ∨ L = ∅ ∨ ∃ C ∈ seeds, L = C ∩ X)
    (h : IsC0Output G X K I D P T) :
    T.card = X.card + 1 ∧ IsMinimumDominating G (insert c J) ∧
      (insert c J).card = J.card + 1 := by
  exact Vega.padded_seeds_lower G X c J seeds K I D P T hp hn hJ hXC hK h

/-- Theorem `thm:strategy`: the concrete strategy `c0` with the guided family, quality and cost together. The family has at most `s + 4` choices; each choice costs at most `4m + 2n` steps to build and the dynamic program makes at most `2n + 1` calls and returns the size of a minimum solution of the forest part; so the choices take at most `(s + 4)((4m + 2n) + (2n + 1))` steps; and every output is a dominating set of at most `|C| + |X|` vertices for every dominating set `C` and of at most `|C| + |X \ (C ∩ X)|` vertices for every seed `C`. -/
theorem c0_strategy_guarantee {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V))
    (hX : ForestOutside G X) :
    (guidedFamily X seeds).card ≤ seeds.length + 4 ∧
    (∀ I D : Finset V, buildCost G X I D ≤ 4 * G.edgeFinset.card + 2 * Fintype.card V) ∧
    (∀ F : RF V, IsRooted G X F → F.calls ≤ 2 * Fintype.card V + 1) ∧
    (∀ I : Finset V, ∃ F : RF V, ∃ k : ℕ,
      (agg (fun v => decide (∃ x ∈ I, G.Adj x v)) F).2.2.1 = some k ∧
        (∃ D, IsMinForestPart G X I D ∧ D.card = k) ∧
        ∀ D', ForestPart G X I D' → k ≤ D'.card) ∧
    (guidedFamily X seeds).card *
        ((4 * G.edgeFinset.card + 2 * Fintype.card V) + (2 * Fintype.card V + 1)) ≤
      (seeds.length + 4) *
        ((4 * G.edgeFinset.card + 2 * Fintype.card V) + (2 * Fintype.card V + 1)) ∧
    (∀ I D P T : Finset V,
      IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T →
        IsDominating G T ∧ (∀ C : Finset V, IsDominating G C → T.card ≤ C.card + X.card) ∧
          ∀ C ∈ seeds, IsDominating G C → T.card ≤ C.card + (X \ (C ∩ X)).card) := by
  exact Vega.c0_strategy_guarantee G X seeds hX

/-- Theorem `thm:additive`, item 1 on a forest: when `X = ∅` is in the family, the output of `c0` has at most `|C|` vertices for every dominating set `C`, so it is a minimum dominating set. -/
theorem c0_forest_optimal {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hXe : X = ∅) (hX : X ∈ K)
    (hC : IsDominating G C) : T.card ≤ C.card := by
  exact Vega.c0_forest_optimal G X K I D P T C h hXe hX hC

/-- Theorem `thm:additive`, last statement on a forest: a dominating set no larger than the output of `c0`, such as the output of Furones, is a minimum dominating set. -/
theorem furones_forest_optimal {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S : Finset V) (h : IsC0Output G X K I D P T) (hXe : X = ∅) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) :
    IsDominating G S ∧ ∀ C, IsDominating G C → S.card ≤ C.card := by
  exact Vega.furones_forest_optimal G X K I D P T S h hXe hX hS hle

/-- Theorem `thm:additive`, ratio form: for `|C| > 0` the output of `c0` has at most `(1 + |X| / |C|) |C|` vertices. -/
theorem c0_ratio {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsDominating G C) (hpos : 0 < C.card) :
    (T.card : ℚ) ≤ (1 + (X.card : ℚ) / C.card) * C.card := by
  exact Vega.c0_ratio G X K I D P T C h hX hC hpos

/-- Corollary `cor:guided`: with the family of the seeds, the output of `c0` has at most `|C| + |X|` vertices for every dominating set `C`. -/
theorem c0_guidedFamily_additive {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hC : IsDominating G C) : T.card ≤ C.card + X.card := by
  exact Vega.c0_guidedFamily_additive G X seeds I D P T C h hC

/-- Corollary `cor:guided`: the same bound for a dominating set no larger than the output of `c0`, such as the output of Furones. -/
theorem furones_guidedFamily_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (seeds : List (Finset V)) (I D P T S C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hS : IsDominating G S) (hle : S.card ≤ T.card)
    (hC : IsDominating G C) :
    IsDominating G S ∧ S.card ≤ C.card + (X \ (C ∩ X)).card := by
  exact Vega.furones_guidedFamily_le G X seeds I D P T S C h hCs hS hle hC

/-- Theorem `thm:sqrtfurones`, ratio form: with `|X| ≤ ⌊√n⌋`, `⌊√n⌋ ≥ 2` and `|C| ≥ 2`, a dominating set no larger than the output of `c0` has at most `⌊√n⌋ |C|` vertices. -/
theorem furones_sqrt_ratio {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S C : Finset V) (n : ℕ) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C)
    (hn : X.card ≤ Nat.sqrt n) (hs : 2 ≤ Nat.sqrt n) (hc : 2 ≤ C.card) :
    S.card ≤ Nat.sqrt n * C.card := by
  exact Vega.furones_sqrt_ratio G X K I D P T S C n h hX hS hle hC hn hs hc

/-- Theorem `thm:paddedcost`, item 4: if every choice `J` of the family has `|J| + |P_J| ≥ r`, the output of `c0` on a padded graph has at least `r + 1` vertices. -/
theorem padded_c0_lower {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (K : Set (Finset V)) (I D P T : Finset V)
    (r : ℕ) (hp : IsPadded G X c) (h : IsC0Output G X K I D P T)
    (hr : ∀ J ∈ K, ∀ D' P' T', IsChoiceOutput G X J D' P' T' → r ≤ J.card + P'.card) :
    r + 1 ≤ T.card := by
  exact Vega.padded_c0_lower G X c K I D P T r hp h hr

/-- Theorem `thm:checks`, item 1: for a minimum dominating set `C`, `γ(G) ≤ |T| ≤ γ(G) + |X|`. -/
theorem check_sandwich {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsMinimumDominating G C) : C.card ≤ T.card ∧ T.card ≤ C.card + X.card := by
  exact Vega.check_sandwich G X K I D P T C h hX hC

/-- Theorem `thm:refined`, item 1: with the family of the seeds, the output of `c0` has at most `|C| + |exposed G X (C ∩ X)|` vertices for every seed `C` that is a dominating set; `exposed G X (C ∩ X)` is the set of the vertices of `X` outside `C` with no neighbour in `C ∩ X`, which is never larger than `X \ (C ∩ X)`. -/
theorem c0_guidedFamily_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hC : IsDominating G C) :
    T.card ≤ C.card + (exposed G X (C ∩ X)).card := by
  exact Vega.c0_guidedFamily_exposed G X seeds I D P T C h hCs hC

/-- Theorem `thm:refined`, item 2: when a seed `C` is a minimum dominating set and every vertex of `X` is in `C` or adjacent to a vertex of `C ∩ X`, the output of `c0` is a minimum dominating set, for every size of `X`. -/
theorem c0_guidedFamily_exact {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hC : IsMinimumDominating G C)
    (hX : ∀ x ∈ X, x ∈ C ∩ X ∨ ∃ y ∈ C ∩ X, G.Adj y x) : T.card = C.card := by
  exact Vega.c0_guidedFamily_exact G X seeds I D P T C h hCs hC hX

/-- Theorem `thm:refined`, item 3: the steps counted by the implementation (`pyChoiceSteps`: vertices visited and adjacency entries read by `_solve_choice` of `furones/almost_tree.py`) for the `|K| ≤ s + 4` choices of the guided family are at most `(s + 4)(4n + 8m)` in all, whatever the sets chosen by the dynamic program. -/
theorem pyChoiceSteps_total {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (D : Finset V → Finset V) :
    ∑ I ∈ guidedFamily X seeds, pyChoiceSteps G X I (D I) ≤
      (seeds.length + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card) := by
  exact Vega.pyChoiceSteps_total G X seeds D

/-- Theorem `thm:portfolio`, item 1: the output of the portfolio is a dominating set no larger than the set of any strategy; if `c0` with the guided family is in the portfolio, it has at most `|C| + |exposed G X (C ∩ X)|` vertices for every seed `C` that is a dominating set. -/
theorem portfolio_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (seeds : List (Finset V)) (I D P T C S : Finset V) (cs : List (Finset V))
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hT : T ∈ cs) (hS : IsPortfolioOutput G cs S) (hCs : C ∈ seeds) (hC : IsDominating G C) :
    IsDominating G S ∧ S.card ≤ C.card + (exposed G X (C ∩ X)).card := by
  exact Vega.portfolio_exposed G X seeds I D P T C S cs h hT hS hCs hC

/-- Theorem `thm:portfolio`, item 2: if a seed `C` is a minimum dominating set and no vertex of `X` is exposed to `C ∩ X`, the output of the portfolio is a minimum dominating set. -/
theorem portfolio_exact {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (seeds : List (Finset V)) (I D P T C S : Finset V) (cs : List (Finset V))
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hT : T ∈ cs) (hS : IsPortfolioOutput G cs S) (hCs : C ∈ seeds)
    (hC : IsMinimumDominating G C) (hX : ∀ x ∈ X, x ∈ C ∩ X ∨ ∃ y ∈ C ∩ X, G.Adj y x) :
    S.card = C.card := by
  exact Vega.portfolio_exact G X seeds I D P T C S cs h hT hS hCs hC hX

/-- Theorem `thm:portfolio`, item 3: the steps of the portfolio are linear in `n + m`, given a linear bound for each strategy other than `c0`, whose steps are at most `(s + 4)(4n + 8m)`. -/
theorem portfolio_steps_linear {ι : Type*} (S : Finset ι) (steps c : ι → ℕ)
    (n m s c0 : ℕ) (h0 : c0 ≤ (s + 4) * (4 * n + 8 * m))
    (h : ∀ i ∈ S, steps i ≤ c i * (n + m)) :
    c0 + ∑ i ∈ S, steps i ≤ (8 * (s + 4) + ∑ i ∈ S, c i) * (n + m) := by
  exact Vega.portfolio_steps_linear S steps c n m s c0 h0 h

/-- Lemma `lem:dp`: for a graph `G` with `G - X` acyclic, the dynamic program of `c0` returns the size of a minimum solution of the forest part at `I`. The forest rooted for the program is obtained inside the proof (`Vega.exists_rooted`). -/
theorem dp_minimum {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (X I : Finset V)
    (hX : ForestOutside G X) (near : V → Bool)
    (hnear : ∀ v, near v = true ↔ ∃ x ∈ I, G.Adj x v) :
    ∃ F : RF V, ∃ k, (agg near F).2.2.1 = some k ∧
      (∃ D, IsMinForestPart G X I D ∧ D.card = k) ∧
      ∀ D', ForestPart G X I D' → k ≤ D'.card := by
  exact Vega.dp_minimum_forest G X I hX near hnear

/-- Lemma `lem:dp`: the dynamic program makes `2 |V(G - X)| + 1` calls, each a constant number of additions and minima, so its work is linear in the size of the forest. -/
theorem dp_calls {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (F : RF V)
    (hF : IsRooted G X F) : F.calls = 2 * F.verts.card + 1 := by
  exact Vega.dp_calls G X F hF

/-- Theorem `thm:portfolio`, item 3, from the programs: the steps of the whole of Furones are linear in `n + m`. The strategies written as programs enter with the steps of their programs (`reverseDelete`, `closedDegree`, `maxCoverage`, `lowDegreeWitness`, `mediumDegreeWitness`, `ownerWitness`, `spanningForestSteps` on the forest `forestGraph G`, `bipartitePass`, `fourSeeds`, `unionReprune` and the pendant and isolated cascade `cascRun`), `baker_ptas` with the cited bound of Baker, the other passes, the auxiliary graph and the two swap searches as in `Vega.StrategyOps` and `Vega.SwapSteps`. -/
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
  exact Vega.furones_programs_linear G X seeds₁ seeds₂ D₁ D₂ D pos pos₁ pos₂ r₁ r₂ r₃ r₄ S cands
    bakerSteps c nK hB hK o f st st' b hq hb hr go₁ go₂ st₁ st₂ fuel₁ fuel₂

/-- Section `sec:main`: a vertex cover of a graph without isolated vertices is a dominating set of its cover graph. -/
theorem cover_isDominating {V : Type*} (G : SimpleGraph V) (C : Finset V)
    (hno : ∀ v, ∃ u, G.Adj v u) (hC : IsVertexCover G C) :
    IsDominating (coverGraph G) (C.map Function.Embedding.inl) := by
  exact Vega.cover_isDominating G C hno hC

/-- Section `sec:main`: a dominating set of the cover graph gives a vertex cover of `G`. -/
theorem toCover_isVertexCover {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (D : Finset (V ⊕ G.edgeSet)) (hD : IsDominating (coverGraph G) D) :
    IsVertexCover G (toCover G D) := by
  exact Vega.toCover_isVertexCover G D hD

/-- Section `sec:main`: the vertex cover obtained from a dominating set of the cover graph has at most as many vertices. -/
theorem toCover_card {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (D : Finset (V ⊕ G.edgeSet)) : (toCover G D).card ≤ D.card := by
  exact Vega.toCover_card G D

/-- Proposition `prop:ugcover`: the hardness of the dominating set on cover graphs follows from the hardness of the vertex cover. -/
theorem ugCoverHard_of (PolyTime : DSAlg → Prop) (PolyTimeVC : VCAlg → Prop) (PEqNP : Prop)
    (hVC : VertexCoverHard PolyTimeVC PEqNP) (hcl : CoverClosed PolyTimeVC PolyTime) :
    UGCoverHard PolyTime PEqNP := by
  exact Vega.ugCoverHard_of PolyTime PolyTimeVC PEqNP hVC hcl

/-- Theorem `thm:main`: if Furones returns on every graph the output of a portfolio, runs in polynomial time, and from some number of vertices on returns on the cover graphs at most `2 - ε` times the vertices of every dominating set, then `P = NP`, by the hardness of the vertex cover within `2 - ε`. -/
theorem thm_main (PolyTime : DSAlg → Prop) (PolyTimeVC : VCAlg → Prop) (PEqNP : Prop)
    (hVC : VertexCoverHard PolyTimeVC PEqNP) (hcl : CoverClosed PolyTimeVC PolyTime)
    (F : DSAlg) (hpoly : PolyTime F)
    (hF : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ cs : List (Finset (Fin n)), IsPortfolioOutput G cs (F n G))
    (hratio : ∃ ε : ℝ, 0 < ε ∧ ∃ m0 : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)), m0 ≤ m →
      IsCoverGraph H → ∀ D : Finset (Fin m), IsDominating H D →
        ((F m H).card : ℝ) ≤ (2 - ε) * D.card) :
    PEqNP := by
  exact Vega.thm_main PolyTime PolyTimeVC PEqNP hVC hcl F hpoly hF hratio

/-- Section `sec:main`: the lists written by the construction of the cover graph are the adjacencies between a vertex and an edge vertex of its cover graph. -/
theorem mem_incLists {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (e : Sym2 V) :
    e ∈ (incLists G).1 u ↔ e ∈ G.edgeSet ∧ u ∈ e := by
  exact Vega.mem_incLists G u e

/-- Section `sec:main`: the adjacency between a vertex and an edge vertex of the cover graph is the membership in the list written by the construction. -/
theorem coverBuild_adj {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (e : G.edgeSet) :
    (coverGraph G).Adj (Sum.inl u) (Sum.inr e) ↔ (e : Sym2 V) ∈ (coverBuild G).1 u := by
  exact Vega.coverBuild_adj G u e

/-- Section `sec:main`: the construction of the cover graph takes at most `2 n + 6 m` steps. -/
theorem coverBuild_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (coverBuild G).2 ≤ 2 * Fintype.card V + 6 * G.edgeFinset.card := by
  exact Vega.coverBuild_steps_le G

/-- Section `sec:main`: the cover graph has one vertex for each vertex and each edge of the graph. -/
theorem coverSize_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    coverSize G = n + G.edgeFinset.card := by
  exact Vega.coverSize_eq G

/-- Section `sec:main`: the cover graph of a graph on `n` vertices has at most `n + n ^ 2` vertices. -/
theorem coverSize_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    coverSize G ≤ n + n * n := by
  exact Vega.coverSize_le G

/-- Section `sec:main`: the construction of the cover graph takes at most `2 n + 6 n ^ 2` steps on a graph on `n` vertices. -/
theorem coverBuild_steps_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (coverBuild G).2 ≤ 2 * n + 6 * (n * n) := by
  exact Vega.coverBuild_steps_bound G

/-- Section `sec:main`: a polynomial bound on the steps of `A` gives a polynomial bound on the steps of the algorithm that builds the cover graph, runs `A` on it and replaces its output. -/
theorem poly_compose {T : ℕ → ℕ} (hT : IsPolyBound T) :
    IsPolyBound (fun n => coverStepBound n + T (n + n * n)) := by
  exact Vega.poly_compose hT

/-- Section `sec:main`: the closure of the polynomial-time algorithms under `coverAlg` follows from the composition of running times. -/
theorem coverClosed_of (RunsIn : DSAlg → (ℕ → ℕ) → Prop) (RunsInVC : VCAlg → (ℕ → ℕ) → Prop)
    (hc : CoverCompose RunsIn RunsInVC) : CoverClosed (PolyOf RunsInVC) (PolyOf RunsIn) := by
  exact Vega.coverClosed_of RunsIn RunsInVC hc

/-- Theorem `thm:main` with the running times given by `RunsIn`: if Furones returns on every graph the output of a portfolio, takes a polynomial number of steps, and from some number of vertices on returns on the cover graphs at most `2 - ε` times the vertices of every dominating set, then `P = NP`. -/
theorem thm_main_timed (RunsIn : DSAlg → (ℕ → ℕ) → Prop) (RunsInVC : VCAlg → (ℕ → ℕ) → Prop)
    (PEqNP : Prop) (hVC : VertexCoverHard (PolyOf RunsInVC) PEqNP)
    (hcl : CoverCompose RunsIn RunsInVC) (F : DSAlg) (hpoly : PolyOf RunsIn F)
    (hF : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ cs : List (Finset (Fin n)), IsPortfolioOutput G cs (F n G))
    (hratio : ∃ ε : ℝ, 0 < ε ∧ ∃ m0 : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)), m0 ≤ m →
      IsCoverGraph H → ∀ D : Finset (Fin m), IsDominating H D →
        ((F m H).card : ℝ) ≤ (2 - ε) * D.card) :
    PEqNP := by
  exact Vega.thm_main_timed RunsIn RunsInVC PEqNP hVC hcl F hpoly hF hratio

/-- Section `sec:main`: the output of the Lean algorithm Furones is the output of a portfolio, so it is a dominating set no larger than the set of each strategy. -/
theorem furonesAlg_portfolio (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsPortfolioOutput G (furonesList G) (furonesAlg n G) := by
  exact Vega.furonesAlg_portfolio n G

open scoped Classical in
/-- Section `sec:main`: the steps of the Lean algorithm Furones are at most `95 n + 90 m + 3`. -/
theorem furonesSteps_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesSteps G ≤ 95 * n + 90 * G.edgeFinset.card + 3 := by
  exact Vega.furonesSteps_le G

open scoped Classical in
/-- Section `sec:main`: the steps of the Lean algorithm Furones on a graph on `n` vertices are at most `95 (n + n ^ 2) + 3`. -/
theorem furonesSteps_bound {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesSteps G ≤ 95 * (n + n * n) + 3 := by
  exact Vega.furonesSteps_bound G

/-- Section `sec:main`: the Lean algorithm Furones is polynomial-time, from the model of running time `FuronesRuns`. -/
theorem furones_polyOf (RunsIn : DSAlg → (ℕ → ℕ) → Prop) (h : FuronesRuns RunsIn) :
    PolyOf RunsIn furonesAlg := by
  exact Vega.furones_polyOf RunsIn h

/-- Theorem `thm:main` for the Lean algorithm Furones: if from some number of vertices on its output on the cover graphs has at most `2 - ε` times the vertices of every dominating set, then `P = NP`. -/
theorem thm_main_furones (RunsIn : DSAlg → (ℕ → ℕ) → Prop)
    (RunsInVC : VCAlg → (ℕ → ℕ) → Prop) (PEqNP : Prop)
    (hVC : VertexCoverHard (PolyOf RunsInVC) PEqNP) (hcl : CoverCompose RunsIn RunsInVC)
    (hF : FuronesRuns RunsIn)
    (hratio : ∃ ε : ℝ, 0 < ε ∧ ∃ m0 : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)), m0 ≤ m →
      IsCoverGraph H → ∀ D : Finset (Fin m), IsDominating H D →
        ((furonesAlg m H).card : ℝ) ≤ (2 - ε) * D.card) :
    PEqNP := by
  exact Vega.thm_main_furones RunsIn RunsInVC PEqNP hVC hcl hF hratio

/-- Section `sec:main`: every mode of `reverse_delete_dominating_set` returns a dominating set. -/
theorem reverseDelete_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (mode : RDMode) : IsDominating G (reverseDelete G mode).1 := by
  exact Vega.reverseDelete_dominating G mode

/-- Section `sec:main`: the pruning keeps a dominating set dominating. -/
theorem prune_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (hD : IsDominating G D) :
    IsDominating G (prune G D).1 := by
  exact Vega.prune_dominating G D hD

/-- Section `sec:main`: `greedy_closed_degree_dominating_set` returns a dominating set. -/
theorem closedDegree_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsDominating G (closedDegree G).1 := by
  exact Vega.closedDegree_dominating G

/-- Section `sec:main`: `low_degree_witness_dominating_set` returns a dominating set. -/
theorem lowDegreeWitness_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsDominating G (lowDegreeWitness G).1 := by
  exact Vega.lowDegreeWitness_dominating G

/-- Section `sec:main`: `medium_degree_witness_dominating_set` returns a dominating set. -/
theorem mediumDegreeWitness_dominating {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : IsDominating G (mediumDegreeWitness G).1 := by
  exact Vega.mediumDegreeWitness_dominating G

/-- Section `sec:main`: `greedy_max_coverage_dominating_set` returns a dominating set. -/
theorem maxCoverage_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsDominating G (maxCoverage G).1 := by
  exact Vega.maxCoverage_dominating G

/-- Section `sec:main`: the output of Furones with the extra strategies is the output of a portfolio, so it is a dominating set no larger than the set of each strategy. -/
theorem furonesAlgWith_portfolio (ex : List ExtraSet) (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsPortfolioOutput G (furonesListWith ex G) (furonesAlgWith ex n G) := by
  exact Vega.furonesAlgWith_portfolio ex n G

open scoped Classical in
/-- Section `sec:main`: if each of the extra strategies takes at most `c (n + n ^ 2) + d` steps, Furones with them takes at most `(95 + s c)(n + n ^ 2) + 3 + s d` steps, for `s` extra strategies. -/
theorem furonesStepsWith_bound (ex : List ExtraSet) (c d : ℕ)
    (hex : ∀ E ∈ ex, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), E.steps n G ≤ c * (n + n * n) + d)
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesStepsWith ex G ≤ (95 + ex.length * c) * (n + n * n) + (3 + ex.length * d) := by
  exact Vega.furonesStepsWith_bound ex c d hex G

/-- Section `sec:main`: Furones with the extra strategies is polynomial-time, from the model of running time `FuronesRunsWith`. -/
theorem furonesWith_polyOf (RunsIn : DSAlg → (ℕ → ℕ) → Prop) (ex : List ExtraSet) (c d : ℕ)
    (hex : ∀ E ∈ ex, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), E.steps n G ≤ c * (n + n * n) + d)
    (h : FuronesRunsWith ex RunsIn) : PolyOf RunsIn (furonesAlgWith ex) := by
  exact Vega.furonesWith_polyOf RunsIn ex c d hex h

/-- Theorem `thm:main` for Furones with the extra strategies: if from some number of vertices on its output on the cover graphs has at most `2 - ε` times the vertices of every dominating set, then `P = NP`. -/
theorem thm_main_furones_with (RunsIn : DSAlg → (ℕ → ℕ) → Prop)
    (RunsInVC : VCAlg → (ℕ → ℕ) → Prop) (PEqNP : Prop)
    (hVC : VertexCoverHard (PolyOf RunsInVC) PEqNP) (hcl : CoverCompose RunsIn RunsInVC)
    (ex : List ExtraSet) (c d : ℕ)
    (hex : ∀ E ∈ ex, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), E.steps n G ≤ c * (n + n * n) + d)
    (hF : FuronesRunsWith ex RunsIn)
    (hratio : ∃ ε : ℝ, 0 < ε ∧ ∃ m0 : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)), m0 ≤ m →
      IsCoverGraph H → ∀ D : Finset (Fin m), IsDominating H D →
        ((furonesAlgWith ex m H).card : ℝ) ≤ (2 - ε) * D.card) :
    PEqNP := by
  exact Vega.thm_main_furones_with RunsIn RunsInVC PEqNP hVC hcl ex c d hex hF hratio

/-- Proposition `prop:certificate`, item 1: every matching of `G` has at most as many edges as every vertex cover of `G` has vertices. -/
theorem matching_card_le_cover {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : IsMatchingSet G M) (C : Finset V) (hC : IsVertexCover G C) : M.card ≤ C.card := by
  exact Vega.matching_card_le_cover G M hM C hC

/-- Proposition `prop:certificate`, item 2: every matching of `G` has at most as many edges as every dominating set of the cover graph of `G` has vertices. -/
theorem matching_card_le_dominating {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M) (D : Finset (V ⊕ G.edgeSet))
    (hD : IsDominating (coverGraph G) D) : M.card ≤ D.card := by
  exact Vega.matching_card_le_dominating G M hM D hD

/-- Proposition `prop:certificate`, item 3: a set `S` with `|S| ≤ c |M|` for a matching `M` of `G` has at most `c` times the vertices of every dominating set of the cover graph of `G`. -/
theorem ratio_of_matching {V : Type*} [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : IsMatchingSet G M) (S : Finset (V ⊕ G.edgeSet)) (c : ℝ) (hc : 0 ≤ c)
    (hS : (S.card : ℝ) ≤ c * M.card) :
    ∀ D : Finset (V ⊕ G.edgeSet), IsDominating (coverGraph G) D → (S.card : ℝ) ≤ c * D.card := by
  exact Vega.ratio_of_matching G M hM S c hc hS

open scoped Classical in
/-- Proposition `prop:certificate`, last claim: the output of Furones is no larger than the greedy `maxCoverage`. -/
theorem furonesAlg_le_maxCoverage (n : ℕ) (G : SimpleGraph (Fin n)) :
    (furonesAlg n G).card ≤ (maxCoverage G).1.card := by
  exact Vega.furonesAlg_le_maxCoverage n G

end Vega.Public
