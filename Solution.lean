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

/-- Theorem thm-main. The forest gap reduction condition implies P = NP. -/
theorem thm_main (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (hard : GapDSHard PolyTime PEqNP)
    (compose : C0GapCompose PolyTimeReduction PolyTime)
    (condition : ForestGapCondition PolyTimeReduction) : PEqNP :=
  Vega.thm_main PolyTimeReduction PolyTime PEqNP hard compose condition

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

/-- The decision rule `approxGapDecide` with an algorithm of ratio `1.5208` accepts every YES
instance and rejects every NO instance of the gap problem for monotone formulas in which each
of the variables occurs in at most four clauses. -/
theorem approxGapDecide_correct (A : MonoAlg)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc 4 → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ 15208 * S.card)
    (p : MonoGapInstance) (hp : p.formula.MaxOcc 4) :
    (p.Yes → approxGapDecide A p = true) ∧ (p.No → approxGapDecide A p = false) := by
  exact Vega.approxGapDecide_correct A hA p hp

/-- With the cited algorithm of Fürer and Yu, the gap problem for monotone formulas in which
each variable occurs in at most four clauses has a polynomial-time decider. -/
theorem gap_maxOcc4_decidable (PolyTimeAlg : MonoAlg → Prop) (PolyTime : MonoGapDecider → Prop)
    (cited : FurerYu4 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (approxGapDecide A)) :
    ∃ D : MonoGapDecider, PolyTime D ∧ ∀ p : MonoGapInstance, p.formula.MaxOcc 4 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  exact Vega.gap_maxOcc4_decidable PolyTimeAlg PolyTime cited compose

/-- The rule `approxGapDecide` with an algorithm of ratio `r / 10000 ≤ 2` decides the gap problem on
the formulas with at most `k` occurrences per variable. -/
theorem approxGapDecide_correct_of (A : MonoAlg) (k r : ℕ) (hr : r ≤ 20000)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc k → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ r * S.card)
    (p : MonoGapInstance) (hp : p.formula.MaxOcc k) :
    (p.Yes → approxGapDecide A p = true) ∧ (p.No → approxGapDecide A p = false) := by
  exact Vega.approxGapDecide_correct_of A k r hr hA p hp

/-- On graphs of maximum degree at most `d`, the rule `dsApproxDecide` decides the Dominating Set gap
problem. -/
theorem dsApproxDecide_correct (A : MonoAlg) (d r : ℕ) (hr : r ≤ 20000)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc (d + 1) → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ r * S.card)
    (p : GapDSInstance) (hdeg : MaxDegreeLe p d) :
    (p.Yes → dsApproxDecide A p = true) ∧ (p.No → dsApproxDecide A p = false) := by
  exact Vega.dsApproxDecide_correct A d r hr hA p hdeg

/-- On graphs of maximum degree at most `d`, an algorithm of ratio `r / 10000 ≤ 2` for
`(d + 1)`-Set Cover gives a polynomial-time decider of the Dominating Set gap problem. -/
theorem gapDS_maxDegree_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d r : ℕ) (hr : r ≤ 20000)
    (cited : SetCoverApprox PolyTimeAlg (d + 1) r)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  exact Vega.gapDS_maxDegree_decidable PolyTimeAlg PolyTime d r hr cited compose

/-- On graphs of maximum degree at most 3, from `FurerYu4`, the Dominating Set gap problem has a
polynomial-time decider. -/
theorem gapDS_maxDegree3_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (cited : FurerYu4 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p 3 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  exact Vega.gapDS_maxDegree3_decidable PolyTimeAlg PolyTime cited compose

/-- On graphs of maximum degree at most 4, from `FurerYu5`, the Dominating Set gap problem has a
polynomial-time decider. -/
theorem gapDS_maxDegree4_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (cited : FurerYu5 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p 4 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  exact Vega.gapDS_maxDegree4_decidable PolyTimeAlg PolyTime cited compose

/-- On graphs of maximum degree at most 5, from `FurerYu6`, the Dominating Set gap problem has a
polynomial-time decider. -/
theorem gapDS_maxDegree5_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (cited : FurerYu6 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p 5 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  exact Vega.gapDS_maxDegree5_decidable PolyTimeAlg PolyTime cited compose

/-- On graphs of maximum degree at most `d`, an algorithm of ratio `r / 10000 ≤ c` for
`(d + 1)`-Set Cover gives a polynomial-time decider of the Dominating Set gap problem with
factor `c` (`γ(G) ≤ b` versus `γ(G) > c b`). -/
theorem gapDS_maxDegree_factor_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d r c : ℕ) (hr : r ≤ 10000 * c)
    (cited : SetCoverApprox PolyTimeAlg (d + 1) r)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsFactorDecide c A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.NoFactor c → D p = false) := by
  exact Vega.gapDS_maxDegree_factor_decidable PolyTimeAlg PolyTime d r c hr cited compose

/-- With the cited algorithm of Duh and Fürer, the Dominating Set gap problem with every factor
`c ≥ H_{d+1} - 1/2` has a polynomial-time decider on the graphs of maximum degree `d ≥ 2`. -/
theorem gapDS_maxDegree_harmonic_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d c : ℕ) (hd : 2 ≤ d)
    (hc : harmonic (d + 1) - 1 / 2 ≤ (c : ℚ)) (cited : DuhFurer PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsFactorDecide c A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.NoFactor c → D p = false) := by
  exact Vega.gapDS_maxDegree_harmonic_decidable PolyTimeAlg PolyTime d c hd hc cited compose

/-- On the graphs of maximum degree `d ≥ 2`, the Dominating Set gap problem with factor `d + 1`
has a polynomial-time decider, from the cited algorithm of Duh and Fürer. -/
theorem gapDS_maxDegree_succ_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d : ℕ) (hd : 2 ≤ d) (cited : DuhFurer PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsFactorDecide (d + 1) A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.NoFactor (d + 1) → D p = false) := by
  exact Vega.gapDS_maxDegree_succ_decidable PolyTimeAlg PolyTime d hd cited compose

/-- The reduction for odd `k ≥ 3`: every graph in which each vertex has at most `k` neighbours
is mapped to a `k`-regular triangle-free graph whose domination number is shifted by a known
amount. -/
theorem maxDegree_oddRegular_reduction {V : Type*} [Fintype V] (k : ℕ) (hk3 : 3 ≤ k)
    (hodd : k % 2 = 1) (G : SimpleGraph V) [Fintype (DartOf G)]
    (hle : ∀ v : V, vdeg G v ≤ k) :
    (∀ q, vdeg (regularize k (parityFix (subdivide G))) q = k) ∧
      NoTriangle (regularize k (parityFix (subdivide G))) ∧
      ∀ b : ℕ,
        (∃ D : Finset _, IsDominating (regularize k (parityFix (subdivide G))) D ∧
            D.card ≤ b + Fintype.card (DartOf G) +
              2 * Fintype.card (ParityIdx (subdivide G)) +
              2 * Fintype.card (PadIdx k (parityFix (subdivide G)))) ↔
          ∃ B : Finset V, IsDominating G B ∧ B.card ≤ b := by
  exact Vega.maxDegree_oddRegular_reduction k hk3 hodd G hle

/-- The reduction for even `k ≥ 4`: every graph in which each vertex has at most `k` neighbours
is mapped to a `k`-regular triangle-free graph whose domination number is shifted by a known
amount. -/
theorem maxDegree_evenRegular_reduction {V : Type*} [Fintype V] (k : ℕ) (hk4 : 4 ≤ k)
    (heven : k % 2 = 0) (G : SimpleGraph V) [Fintype (DartOf G)]
    (hle : ∀ v : V, vdeg G v ≤ k) :
    (∀ q, vdeg (regularize k (evenFix (subdivide G))) q = k) ∧
      NoTriangle (regularize k (evenFix (subdivide G))) ∧
      ∀ b : ℕ,
        (∃ D : Finset _, IsDominating (regularize k (evenFix (subdivide G))) D ∧
            D.card ≤ 2 * (b + Fintype.card (DartOf G)) +
              2 * Fintype.card (OddIdx (subdivide G)) +
              2 * Fintype.card (PadIdx k (evenFix (subdivide G)))) ↔
          ∃ B : Finset V, IsDominating G B ∧ B.card ≤ b := by
  exact Vega.maxDegree_evenRegular_reduction k hk4 heven G hle

/-- For odd `k ≥ 3`: from the cited NP-hardness of Dominating Set on graphs of maximum degree 3,
a polynomial-time algorithm that decides `γ(G) ≤ b` on the `k`-regular triangle-free graphs
implies `P = NP`. -/
theorem regularTF_odd_hard (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (k : ℕ)
    (hk3 : 3 ≤ k) (hodd : k % 2 = 1) (hard : DSMaxDegree3Hard PolyTime PEqNP)
    (compose : ∀ A : GapDSDecider, PolyTime A →
      PolyTime (fun (p : GapDSInstance) => A (oddRegInstance k p)))
    (alg : ∃ A : GapDSDecider, PolyTime A ∧
      ∀ p : GapDSInstance, RegularTF p k → (A p = true ↔ p.Yes)) : PEqNP := by
  exact Vega.regularTF_odd_hard PolyTime PEqNP k hk3 hodd hard compose alg

/-- For even `k ≥ 4`: from the cited NP-hardness of Dominating Set on graphs of maximum degree 3,
a polynomial-time algorithm that decides `γ(G) ≤ b` on the `k`-regular triangle-free graphs
implies `P = NP`. -/
theorem regularTF_even_hard (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (k : ℕ)
    (hk4 : 4 ≤ k) (heven : k % 2 = 0) (hard : DSMaxDegree3Hard PolyTime PEqNP)
    (compose : ∀ A : GapDSDecider, PolyTime A →
      PolyTime (fun (p : GapDSInstance) => A (evenRegInstance k p)))
    (alg : ∃ A : GapDSDecider, PolyTime A ∧
      ∀ p : GapDSInstance, RegularTF p k → (A p = true ↔ p.Yes)) : PEqNP := by
  exact Vega.regularTF_even_hard PolyTime PEqNP k hk4 heven hard compose alg

/-- Theorem `thm-main` with a general factor `c`: the forest gap reduction condition with factor
`c` implies `P = NP`. -/
theorem thm_main_factor (c : ℕ) (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (hard : GapDSHardFactor PolyTime PEqNP c)
    (compose : C0FactorCompose c PolyTimeReduction PolyTime)
    (condition : ForestGapConditionFactor c PolyTimeReduction) : PEqNP := by
  exact Vega.thm_main_factor c PolyTimeReduction PolyTime PEqNP hard compose condition

/-- Theorem `thm-main` with a real factor `ρ ≥ 0` on a class `S` of instances. -/
theorem thm_main_real (S : GapDSInstance → Prop) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (PolyTimeReduction : ForestGapReduction → Prop) (PolyTime : GapDSDecider → Prop)
    (PEqNP : Prop) (hard : GapDSHardOn PolyTime PEqNP S ρ)
    (compose : C0RealCompose ρ PolyTimeReduction PolyTime)
    (condition : ForestGapConditionOn S ρ PolyTimeReduction) : PEqNP := by
  exact Vega.thm_main_real S ρ hρ PolyTimeReduction PolyTime PEqNP hard compose condition

/-- Theorem `thm-main` on graphs of maximum degree `B` with the factor `ln B - K ln ln B` of the
cited hardness `ChlebikDegreeHard`. -/
theorem thm_main_log (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) (PEqNP : Prop)
    (cited : ChlebikDegreeHard PolyTime PEqNP) :
    ∃ (K : ℝ) (B₀ : ℕ), 0 < K ∧ ∀ B : ℕ, B₀ ≤ B →
      0 ≤ Real.log (B : ℝ) - K * Real.log (Real.log (B : ℝ)) →
      C0RealCompose (Real.log (B : ℝ) - K * Real.log (Real.log (B : ℝ)))
        PolyTimeReduction PolyTime →
      ForestGapConditionOn
        (fun (p : GapDSInstance) => ∀ (x : Fin p.n) (T : Finset (Fin p.n)),
          (∀ v ∈ T, p.graph.Adj v x) → T.card ≤ B)
        (Real.log (B : ℝ) - K * Real.log (Real.log (B : ℝ))) PolyTimeReduction → PEqNP := by
  exact Vega.thm_main_log PolyTimeReduction PolyTime PEqNP cited

end Vega.Public
