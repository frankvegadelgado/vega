module

public import Vega.CitedResults

@[expose] public section

/-!
# The gap problem for monotone formulas with at most four occurrences per variable

A monotone CNF formula in which every variable occurs in at most four clauses is an instance of
4-Set Cover (the variables are the sets, the clauses are the elements). The decision rule
`approxGapDecide` runs an algorithm and accepts exactly when its set of true variables satisfies
the formula and has at most twice the budget. With the cited algorithm `FurerYu4` (ratio
`1.5208 < 2`):

* `approxGapDecide_correct`: the rule accepts every YES instance (some satisfying set has at most
  `b` true variables) and rejects every NO instance (every satisfying set has more than `2 b`);
* `gap_maxOcc4_decidable`: from `FurerYu4` and the hypothesis that the rule is polynomial-time
  when the algorithm is, the gap problem on these formulas has a polynomial-time decider.

For graphs, `dsFormula` is the formula `φ_G` (one variable per vertex, one clause `N[v]` per
vertex); its satisfying sets are the dominating sets (`dsFormula_satisfies_iff`), and when every
vertex has at most `d` neighbours (`MaxDegreeLe`) each variable occurs in at most `d + 1` clauses
(`dsFormula_maxOcc`). Hence:

* `approxGapDecide_correct_of`: the rule is correct for every ratio `r / 10000 ≤ 2`;
* `dsApproxDecide_correct`, `gapDS_maxDegree_decidable`: on graphs of maximum degree at most `d`
  the Dominating Set gap problem (`γ(G) ≤ b` versus `γ(G) > 2 b`) has a polynomial-time decider
  from an algorithm of ratio at most 2 for `(d + 1)`-Set Cover;
* `gapDS_maxDegree3_decidable`, `gapDS_maxDegree4_decidable`, `gapDS_maxDegree5_decidable`: the
  cases `d = 3, 4, 5` (in particular 3-, 4- and 5-regular graphs, triangle-free or not) from
  `FurerYu4`, `FurerYu5` and `FurerYu6`.

With a general factor `c` in place of 2 (`GapDSInstance.NoFactor`: `γ(G) > c b` on NO inputs):

* `factorGapDecide_correct`, `dsFactorDecide_correct`, `gapDS_maxDegree_factor_decidable`: an
  algorithm of ratio at most `c` for `(d + 1)`-Set Cover gives a polynomial-time decider;
* `gapDS_maxDegree_harmonic_decidable`: from the cited algorithm `DuhFurer` (ratio
  `H_{d+1} - 1/2`), every factor `c ≥ H_{d+1} - 1/2` on graphs of maximum degree `d ≥ 2`;
* `gapDS_maxDegree_succ_decidable`: the factor `d + 1`.

These statements concern the gap only. Deciding `γ(G) ≤ b` exactly remains NP-hard on planar
graphs of maximum degree 3 [Garey and Johnson, *Computers and Intractability*, 1979].
-/

namespace Vega

/-- Run the algorithm and accept exactly when its set satisfies the formula and has at most twice
the budget of true variables. -/
def approxGapDecide (A : MonoAlg) (p : MonoGapInstance) : Bool :=
  decide (p.formula.Satisfies (A p.formula)) && decide ((A p.formula).card ≤ 2 * p.budget)

/-- An algorithm with ratio `1.5208` on the formulas with at most four occurrences per variable
gives a rule that accepts every YES instance and rejects every NO instance. -/
theorem approxGapDecide_correct (A : MonoAlg)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc 4 → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ 15208 * S.card)
    (p : MonoGapInstance) (hp : p.formula.MaxOcc 4) :
    (p.Yes → approxGapDecide A p = true) ∧ (p.No → approxGapDecide A p = false) := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    obtain ⟨hsat, hratio⟩ := hA p.formula hp S hS
    have hle : (A p.formula).card ≤ 2 * p.budget := by omega
    simp only [approxGapDecide, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hsat, hle⟩
  · intro hNo
    cases h : approxGapDecide A p with
    | false => rfl
    | true =>
      simp only [approxGapDecide, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hsat, hle⟩ := h
      have hlt := hNo _ hsat
      omega

/-- Theorem. With the cited algorithm of Fürer and Yu, the gap problem for monotone formulas in
which every variable occurs in at most four clauses has a polynomial-time decider. -/
theorem gap_maxOcc4_decidable (PolyTimeAlg : MonoAlg → Prop) (PolyTime : MonoGapDecider → Prop)
    (cited : FurerYu4 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (approxGapDecide A)) :
    ∃ D : MonoGapDecider, PolyTime D ∧ ∀ p : MonoGapInstance, p.formula.MaxOcc 4 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  obtain ⟨A, hA, hratio⟩ := cited
  exact ⟨approxGapDecide A, compose A hA, fun p hp => approxGapDecide_correct A hratio p hp⟩

/-- The rule accepts every YES instance and rejects every NO instance on the formulas with at
most `k` occurrences per variable, for every algorithm of ratio `r / 10000 ≤ 2` on them. -/
theorem approxGapDecide_correct_of (A : MonoAlg) (k r : ℕ) (hr : r ≤ 20000)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc k → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ r * S.card)
    (p : MonoGapInstance) (hp : p.formula.MaxOcc k) :
    (p.Yes → approxGapDecide A p = true) ∧ (p.No → approxGapDecide A p = false) := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    obtain ⟨hsat, hratio⟩ := hA p.formula hp S hS
    have hmul : r * S.card ≤ 20000 * p.budget := Nat.mul_le_mul hr hcard
    have h1 : (A p.formula).card * 10000 ≤ 20000 * p.budget := le_trans hratio hmul
    have hle : (A p.formula).card ≤ 2 * p.budget := by omega
    simp only [approxGapDecide, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hsat, hle⟩
  · intro hNo
    cases h : approxGapDecide A p with
    | false => rfl
    | true =>
      simp only [approxGapDecide, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hsat, hle⟩ := h
      have hlt := hNo _ hsat
      omega

/-- Every vertex of the graph of the gap instance has at most `d` neighbours. -/
def MaxDegreeLe (p : GapDSInstance) (d : ℕ) : Prop :=
  ∀ (x : Fin p.n) (T : Finset (Fin p.n)), (∀ v ∈ T, p.graph.Adj v x) → T.card ≤ d

/-- The formula `φ_G` of a Dominating Set gap instance: one variable for each vertex and, for
each vertex `v`, the clause made of the variables of the closed neighbourhood `N[v]`. -/
def dsFormula (p : GapDSInstance) [DecidableRel p.graph.Adj] : MonotoneCNF where
  nvars := p.n
  clauses := (List.finRange p.n).map
    (fun (v : Fin p.n) => insert v (Finset.univ.filter (fun (u : Fin p.n) => p.graph.Adj v u)))

/-- The sets of true variables that satisfy `φ_G` are the dominating sets of `G`. -/
theorem dsFormula_satisfies_iff (p : GapDSInstance) [DecidableRel p.graph.Adj]
    (S : Finset (Fin p.n)) : (dsFormula p).Satisfies S ↔ IsDominating p.graph S := by
  constructor
  · intro h v
    obtain ⟨u, hu⟩ := h _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and] at hu
    rcases hu with ⟨rfl | hadj, huS⟩
    · exact Or.inl huS
    · exact Or.inr ⟨u, huS, hadj.symm⟩
  · intro h c hc
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
    rcases h v with hv | ⟨u, huS, hadj⟩
    · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hv⟩⟩
    · exact ⟨u, Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩), huS⟩⟩

/-- When every vertex has at most `d` neighbours, every variable of `φ_G` occurs in at most
`d + 1` clauses: the variable of `x` occurs in the clause of `v` exactly when `v ∈ N[x]`. -/
theorem dsFormula_maxOcc (p : GapDSInstance) [DecidableRel p.graph.Adj] (d : ℕ)
    (hdeg : MaxDegreeLe p d) : (dsFormula p).MaxOcc (d + 1) := by
  intro x
  letI : DecidablePred (fun u : Fin p.n => p.graph.Adj x u) := fun u => inferInstance
  letI : DecidablePred (fun v : Fin p.n => p.graph.Adj v x) := fun v => inferInstance
  have hT : (Finset.univ.filter (fun (v : Fin p.n) => p.graph.Adj v x)).card ≤ d :=
    hdeg x _ (fun (v : Fin p.n)
      (hv : v ∈ Finset.univ.filter (fun (w : Fin p.n) => p.graph.Adj w x)) =>
        (Finset.mem_filter.mp hv).2)
  show List.countP (fun (c : Finset (Fin p.n)) => decide (x ∈ c))
      ((List.finRange p.n).map (fun (v : Fin p.n) =>
        insert v (Finset.univ.filter (fun (u : Fin p.n) => p.graph.Adj v u)))) ≤ d + 1
  rw [List.countP_map, List.countP_eq_length_filter]
  set L : List (Fin p.n) := (List.finRange p.n).filter
    ((fun (c : Finset (Fin p.n)) => decide (x ∈ c)) ∘ (fun (v : Fin p.n) =>
      insert v (Finset.univ.filter (fun (u : Fin p.n) => p.graph.Adj v u)))) with hL
  have hnd : L.Nodup := by
    rw [hL]
    exact (List.nodup_finRange p.n).filter _
  have hsub : L.toFinset ⊆ insert x (Finset.univ.filter (fun (v : Fin p.n) => p.graph.Adj v x)) := by
    intro v hv
    have hv' : v ∈ (List.finRange p.n).filter
        ((fun (c : Finset (Fin p.n)) => decide (x ∈ c)) ∘ (fun (w : Fin p.n) =>
          insert w (Finset.univ.filter (fun (u : Fin p.n) => p.graph.Adj w u)))) := by
      simpa [hL, List.mem_toFinset] using hv
    rw [List.mem_filter] at hv'
    obtain ⟨-, hmem⟩ := hv'
    simp only [Function.comp_apply, decide_eq_true_eq, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and] at hmem ⊢
    rcases hmem with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (insert x (Finset.univ.filter (fun (v : Fin p.n) => p.graph.Adj v x))).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun (v : Fin p.n) => p.graph.Adj v x)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ d + 1 := Nat.add_le_add_right hT 1

/-- The gap instance of Min-Ones Monotone SAT of a Dominating Set gap instance: `φ_G` with the
same budget. -/
def dsGap (p : GapDSInstance) [DecidableRel p.graph.Adj] : MonoGapInstance :=
  ⟨dsFormula p, p.budget⟩

theorem dsGap_yes_iff (p : GapDSInstance) [DecidableRel p.graph.Adj] :
    (dsGap p).Yes ↔ p.Yes := by
  constructor
  · rintro ⟨S, hS, hc⟩
    exact ⟨S, (dsFormula_satisfies_iff p S).1 hS, hc⟩
  · rintro ⟨C, hC, hc⟩
    exact ⟨C, (dsFormula_satisfies_iff p C).2 hC, hc⟩

theorem dsGap_no_iff (p : GapDSInstance) [DecidableRel p.graph.Adj] :
    (dsGap p).No ↔ p.No := by
  constructor
  · intro h C hC
    exact h C ((dsFormula_satisfies_iff p C).2 hC)
  · intro h S hS
    exact h S ((dsFormula_satisfies_iff p S).1 hS)

open scoped Classical in
/-- For a Dominating Set gap instance: build `φ_G` and run the rule `approxGapDecide`. -/
noncomputable def dsApproxDecide (A : MonoAlg) (p : GapDSInstance) : Bool :=
  approxGapDecide A (dsGap p)

open scoped Classical in
/-- On graphs in which every vertex has at most `d` neighbours, an algorithm of ratio
`r / 10000 ≤ 2` on the formulas with at most `d + 1` occurrences per variable gives a rule that
accepts every YES instance and rejects every NO instance of the Dominating Set gap problem. -/
theorem dsApproxDecide_correct (A : MonoAlg) (d r : ℕ) (hr : r ≤ 20000)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc (d + 1) → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ r * S.card)
    (p : GapDSInstance) (hdeg : MaxDegreeLe p d) :
    (p.Yes → dsApproxDecide A p = true) ∧ (p.No → dsApproxDecide A p = false) := by
  have h := approxGapDecide_correct_of A (d + 1) r hr hA (dsGap p) (dsFormula_maxOcc p d hdeg)
  exact ⟨fun hy => h.1 ((dsGap_yes_iff p).2 hy), fun hn => h.2 ((dsGap_no_iff p).2 hn)⟩

/-- Theorem. On graphs in which every vertex has at most `d` neighbours, an algorithm of ratio
`r / 10000 ≤ 2` for `(d + 1)`-Set Cover gives a polynomial-time decider of the Dominating Set
gap problem. -/
theorem gapDS_maxDegree_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d r : ℕ) (hr : r ≤ 20000)
    (cited : SetCoverApprox PolyTimeAlg (d + 1) r)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  obtain ⟨A, hA, hratio⟩ := cited
  exact ⟨dsApproxDecide A, compose A hA,
    fun p hp => dsApproxDecide_correct A d r hr hratio p hp⟩

/-- Maximum degree 3 (in particular 3-regular graphs), from `FurerYu4`. -/
theorem gapDS_maxDegree3_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (cited : FurerYu4 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p 3 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) :=
  gapDS_maxDegree_decidable PolyTimeAlg PolyTime 3 15208 (by omega) cited compose

/-- Maximum degree 4 (in particular 4-regular graphs), from `FurerYu5`. -/
theorem gapDS_maxDegree4_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (cited : FurerYu5 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p 4 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) :=
  gapDS_maxDegree_decidable PolyTimeAlg PolyTime 4 17333 (by omega) cited compose

/-- Maximum degree 5 (in particular 5-regular graphs), from `FurerYu6`. -/
theorem gapDS_maxDegree5_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (cited : FurerYu6 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p 5 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) :=
  gapDS_maxDegree_decidable PolyTimeAlg PolyTime 5 18667 (by omega) cited compose

/-! ## The gap problem with a general factor -/

/-- Run the algorithm and accept exactly when its set satisfies the formula and has at most `c`
times the budget of true variables. -/
def factorGapDecide (c : ℕ) (A : MonoAlg) (p : MonoGapInstance) : Bool :=
  decide (p.formula.Satisfies (A p.formula)) && decide ((A p.formula).card ≤ c * p.budget)

/-- For every algorithm of ratio `r / 10000 ≤ c` on the formulas in which each variable occurs in
at most `k` clauses, the rule accepts every YES instance (some satisfying set has at most `b` true ones) and
rejects every NO instance with factor `c` (every satisfying set has more than `c b`). -/
theorem factorGapDecide_correct (c : ℕ) (A : MonoAlg) (k r : ℕ) (hr : r ≤ 10000 * c)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc k → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ r * S.card)
    (p : MonoGapInstance) (hp : p.formula.MaxOcc k) :
    (p.Yes → factorGapDecide c A p = true) ∧
      (p.NoFactor c → factorGapDecide c A p = false) := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    obtain ⟨hsat, hratio⟩ := hA p.formula hp S hS
    have hmul : r * S.card ≤ 10000 * c * p.budget := Nat.mul_le_mul hr hcard
    have heq : 10000 * c * p.budget = c * p.budget * 10000 := by ring
    have h1 : (A p.formula).card * 10000 ≤ c * p.budget * 10000 :=
      le_trans hratio (le_trans hmul (le_of_eq heq))
    have hle : (A p.formula).card ≤ c * p.budget :=
      Nat.le_of_mul_le_mul_right h1 (by norm_num)
    simp only [factorGapDecide, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hsat, hle⟩
  · intro hNo
    cases h : factorGapDecide c A p with
    | false => rfl
    | true =>
      simp only [factorGapDecide, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hsat, hle⟩ := h
      have hlt := hNo _ hsat
      exact absurd hlt (Nat.not_lt.mpr hle)

theorem dsGap_noFactor_iff (p : GapDSInstance) [DecidableRel p.graph.Adj] (c : ℕ) :
    (dsGap p).NoFactor c ↔ p.NoFactor c := by
  constructor
  · intro h C hC
    exact h C ((dsFormula_satisfies_iff p C).2 hC)
  · intro h S hS
    exact h S ((dsFormula_satisfies_iff p S).1 hS)

open scoped Classical in
/-- For a Dominating Set gap instance: build `φ_G` and run the rule `factorGapDecide`. -/
noncomputable def dsFactorDecide (c : ℕ) (A : MonoAlg) (p : GapDSInstance) : Bool :=
  factorGapDecide c A (dsGap p)

open scoped Classical in
/-- On graphs in which every vertex has at most `d` neighbours, an algorithm of ratio
`r / 10000 ≤ c` on the formulas with at most `d + 1` occurrences per variable gives a rule that
accepts every YES instance (`γ(G) ≤ b`) and rejects every NO instance with factor `c`
(`γ(G) > c b`). -/
theorem dsFactorDecide_correct (c : ℕ) (A : MonoAlg) (d r : ℕ) (hr : r ≤ 10000 * c)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc (d + 1) → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ r * S.card)
    (p : GapDSInstance) (hdeg : MaxDegreeLe p d) :
    (p.Yes → dsFactorDecide c A p = true) ∧ (p.NoFactor c → dsFactorDecide c A p = false) := by
  have h := factorGapDecide_correct c A (d + 1) r hr hA (dsGap p) (dsFormula_maxOcc p d hdeg)
  exact ⟨fun hy => h.1 ((dsGap_yes_iff p).2 hy), fun hn => h.2 ((dsGap_noFactor_iff p c).2 hn)⟩

/-- Theorem. On graphs in which every vertex has at most `d` neighbours, an algorithm of ratio
`r / 10000 ≤ c` for `(d + 1)`-Set Cover gives a polynomial-time decider of the Dominating Set gap
problem with factor `c`. -/
theorem gapDS_maxDegree_factor_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d r c : ℕ) (hr : r ≤ 10000 * c)
    (cited : SetCoverApprox PolyTimeAlg (d + 1) r)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsFactorDecide c A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.NoFactor c → D p = false) := by
  obtain ⟨A, hA, hratio⟩ := cited
  exact ⟨dsFactorDecide c A, compose A hA,
    fun p hp => dsFactorDecide_correct c A d r hr hratio p hp⟩

/-- Theorem. With the cited algorithm of Duh and Fürer (ratio `H_{d+1} - 1/2` on graphs of
maximum degree `d ≥ 2`), the Dominating Set gap problem with every factor `c ≥ H_{d+1} - 1/2`
has a polynomial-time decider on the graphs in which every vertex has at most `d` neighbours. -/
theorem gapDS_maxDegree_harmonic_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d c : ℕ) (hd : 2 ≤ d)
    (hc : harmonic (d + 1) - 1 / 2 ≤ (c : ℚ)) (cited : DuhFurer PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsFactorDecide c A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.NoFactor c → D p = false) := by
  have hrat : (10000 : ℚ) * (harmonic (d + 1) - 1 / 2) ≤ ((10000 * c : ℕ) : ℚ) := by
    push_cast
    linarith
  exact gapDS_maxDegree_factor_decidable PolyTimeAlg PolyTime d (10000 * c) c (le_refl _)
    (cited (d + 1) (10000 * c) (by omega) hrat) compose

/-- The `n`-th harmonic number is at most `n`. -/
theorem harmonic_le_nat (n : ℕ) : harmonic n ≤ (n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    have hpos : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_succ]
      linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ (n : ℚ))]
    have h1 : (((n + 1 : ℕ) : ℚ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpos
    have h2 : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := Nat.cast_succ n
    linarith

/-- Theorem. On the graphs in which every vertex has at most `d ≥ 2` neighbours (in particular
the `d`-regular graphs), the Dominating Set gap problem with factor `d + 1` (`γ(G) ≤ b` versus
`γ(G) > (d + 1) b`) has a polynomial-time decider, from the cited algorithm of Duh and Fürer. -/
theorem gapDS_maxDegree_succ_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d : ℕ) (hd : 2 ≤ d) (cited : DuhFurer PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsFactorDecide (d + 1) A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.NoFactor (d + 1) → D p = false) := by
  have h := harmonic_le_nat (d + 1)
  exact gapDS_maxDegree_harmonic_decidable PolyTimeAlg PolyTime d (d + 1) hd (by linarith)
    cited compose

end Vega
