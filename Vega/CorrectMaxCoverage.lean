module

public import Mathlib
public import Vega.MeteredCover
public import Vega.Correct

@[expose] public section

/-!
# `maxCoverage` returns a dominating set

`Vega.MeteredCover` writes `greedy_max_coverage_dominating_set` as a program with a lazy bucket
queue. This module proves that its output dominates the graph.

The state of the queue (`CovState`) satisfies three invariants at the beginning of each round.

* `CovR`: a vertex is undominated exactly when it is neither selected nor adjacent to a selected
  vertex.
* `CovL`: the gain of an unselected vertex is at least the number of undominated vertices of its
  closed neighbourhood.
* `CovBex`: an unselected vertex of positive gain `g` has `g` at most the pointer `top`, and an
  entry in the bucket `g`.

Popping discards stale entries without touching the entry of any vertex of positive gain
(`popNext_inv`), and when the pointer reaches `0` no unselected vertex has positive gain
(`popNext_none`). While a vertex `w` becomes dominated, the gains of the vertices of its closed
neighbourhood are decremented one at a time, so the lower bound holds with a slack of one for the
vertices still to be decremented (`CovSl`, `decLoop_inv`). If the queue returned nothing while a
vertex `u` is undominated, `u` would be unselected with gain at least one (`CovL`), against
`CovBex` and the pointer `0`. The rounds therefore end with no undominated vertex, after at most
`n` selections (`coverRun_dominating`), and the pruning keeps the set dominating
(`maxCoverage_dominating`).
-/

namespace Vega

open Finset

/-- `CovBex ex st`: every unselected vertex `z`, other than `ex`, with positive gain `g`, has
`g ≤ top` and an entry in the bucket `g`. -/
def CovBex {V : Type*} (ex : Option V) (st : CovState V) : Prop :=
  ∀ z, z ∉ st.sel → ex ≠ some z → 1 ≤ st.gain z →
    st.gain z ≤ st.top ∧ z ∈ st.buckets (st.gain z)

/-- A vertex is undominated exactly when no selected vertex is in its closed neighbourhood. -/
def CovR {V : Type*} (G : SimpleGraph V) (st : CovState V) : Prop :=
  ∀ x, x ∈ st.und ↔ ¬ (x ∈ st.sel ∨ ∃ y ∈ st.sel, G.Adj y x)

/-- The gain is at least the number of undominated vertices of the closed neighbourhood. -/
def CovL {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : CovState V) : Prop :=
  ∀ z, z ∉ st.sel → ((cn G z).filter (fun x => x ∈ st.und)).card ≤ st.gain z

/-- `CovL` with a slack of one for the vertices of the list. -/
def CovSl {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : CovState V) (zs : List V) : Prop :=
  ∀ z, z ∉ st.sel →
    ((cn G z).filter (fun x => x ∈ st.und)).card + (if z ∈ zs then 1 else 0) ≤ st.gain z

theorem covSl_nil {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st : CovState V) (h : CovSl G st []) : CovL G st := by
  intro z hz
  have := h z hz
  simpa using this

theorem bex_mono {V : Type*} (st : CovState V) (h : CovBex none st) (ex : Option V) :
    CovBex ex st :=
  fun z hz _ h1 => h z hz (fun h' => by cases h') h1

theorem bex_pop {V : Type*} [DecidableEq V] (st : CovState V) (c : V) (rest : List V)
    (hb : st.buckets st.top = c :: rest) (ex : Option V) (hB : CovBex ex st)
    (hc : ex = some c ∨ c ∈ st.sel ∨ st.gain c ≠ st.top) :
    CovBex ex { st with buckets := Function.update st.buckets st.top rest } := by
  intro z hz hex h1
  obtain ⟨h2, h3⟩ := hB z hz hex h1
  refine ⟨h2, ?_⟩
  show z ∈ Function.update st.buckets st.top rest (st.gain z)
  rw [Function.update_apply]
  by_cases hg : st.gain z = st.top
  · rw [ite_eq_left hg]
    have h4 : z ∈ c :: rest := by
      rw [← hb]
      rw [hg] at h3
      exact h3
    rcases List.mem_cons.mp h4 with h5 | h5
    · exfalso
      rcases hc with h | h | h
      · exact hex (by rw [h5]; exact h)
      · exact hz (by rw [h5]; exact h)
      · apply h
        rw [← h5]
        exact hg
    · exact h5
  · rw [ite_eq_right hg]
    exact h3

theorem bex_down {V : Type*} (st : CovState V) (h0 : st.top ≠ 0) (hb : st.buckets st.top = [])
    (ex : Option V) (hB : CovBex ex st) : CovBex ex { st with top := st.top - 1 } := by
  intro z hz hex h1
  obtain ⟨h2, h3⟩ := hB z hz hex h1
  have hne : st.gain z ≠ st.top := by
    intro hg
    rw [hg, hb] at h3
    simp at h3
  refine ⟨?_, h3⟩
  show st.gain z ≤ st.top - 1
  omega

theorem popNext_inv {V : Type*} [DecidableEq V] :
    ∀ (fuel : ℕ) (st : CovState V) (o : Option V) (sp : CovState V) (k : ℕ),
      popNext fuel st = (o, sp, k) → CovBex none st →
      sp.gain = st.gain ∧ sp.sel = st.sel ∧ sp.und = st.und ∧ CovBex o sp := by
  intro fuel
  induction fuel with
  | zero =>
    intro st o sp k h hB
    simp only [popNext, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, hB⟩
  | succ f ih =>
    intro st o sp k h hB
    simp only [popNext] at h
    by_cases h0 : st.top = 0
    · rw [ite_eq_left h0] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, hB⟩
    · rw [ite_eq_right h0] at h
      rcases hb : st.buckets st.top with _ | ⟨c, rest⟩
      · simp only [hb] at h
        rcases hr : popNext f { st with top := st.top - 1 } with ⟨o', sp', k'⟩
        simp only [hr, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨a1, a2, a3, a4⟩ := ih _ _ _ _ hr (bex_down st h0 hb none hB)
        exact ⟨a1, a2, a3, a4⟩
      · simp only [hb] at h
        by_cases hc : c ∈ st.sel ∨ st.gain c ≠ st.top
        · rw [ite_eq_left hc] at h
          rcases hr : popNext f
              { st with buckets := Function.update st.buckets st.top rest } with ⟨o', sp', k'⟩
          simp only [hr, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨a1, a2, a3, a4⟩ :=
            ih _ _ _ _ hr (bex_pop st c rest hb none hB (Or.inr hc))
          exact ⟨a1, a2, a3, a4⟩
        · rw [ite_eq_right hc] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨rfl, rfl, rfl,
            bex_pop st c rest hb (some c) (bex_mono st hB _) (Or.inl rfl)⟩

/-- When the queue returns nothing, the pointer is `0`, if the fuel is large enough. -/
theorem popNext_none {V : Type*} [DecidableEq V] :
    ∀ (fuel : ℕ) (st : CovState V) (sp : CovState V) (k : ℕ),
      popNext fuel st = (none, sp, k) → covPhi st + st.top < fuel → sp.top = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st sp k h hlt
    omega
  | succ f ih =>
    intro st sp k h hlt
    simp only [popNext] at h
    by_cases h0 : st.top = 0
    · rw [ite_eq_left h0] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, rfl, _⟩ := h
      exact h0
    · rw [ite_eq_right h0] at h
      rcases hb : st.buckets st.top with _ | ⟨c, rest⟩
      · simp only [hb] at h
        rcases hr : popNext f { st with top := st.top - 1 } with ⟨o', sp', k'⟩
        simp only [hr, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hp := covPhi_dec_top st h0 hb
        refine ih _ _ _ hr ?_
        show covPhi { st with top := st.top - 1 } + (st.top - 1) < f
        rw [hp]
        omega
      · simp only [hb] at h
        have hp := covPhi_pop st c rest hb
        by_cases hc : c ∈ st.sel ∨ st.gain c ≠ st.top
        · rw [ite_eq_left hc] at h
          rcases hr : popNext f
              { st with buckets := Function.update st.buckets st.top rest } with ⟨o', sp', k'⟩
          simp only [hr, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ih _ _ _ hr ?_
          show covPhi { st with buckets := Function.update st.buckets st.top rest } + st.top < f
          omega
        · rw [ite_eq_right hc] at h
          exact absurd h (by simp)

theorem decStep_gain {V : Type*} [DecidableEq V] (st : CovState V) (z : V) (st' : CovState V)
    (a : ℕ) (h : decStep st z = (st', a)) :
    ∀ x, st'.gain x = if x = z ∧ z ∉ st.sel then st.gain x - 1 else st.gain x := by
  intro x
  unfold decStep at h
  split_ifs at h with h1 h2
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [h1]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    by_cases hxz : x = z <;> simp [Function.update_apply, hxz, h1]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    by_cases hxz : x = z <;> simp [Function.update_apply, hxz, h1]

theorem decStep_B {V : Type*} [DecidableEq V] (st : CovState V) (z : V) (st' : CovState V)
    (a : ℕ) (h : decStep st z = (st', a)) (hB : CovBex none st) : CovBex none st' := by
  unfold decStep at h
  split_ifs at h with h1 h2
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hB
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro x hx _ hg
    have hx' : x ∉ st.sel := hx
    by_cases hxz : x = z
    · have hgx : Function.update st.gain z (st.gain z - 1) x = st.gain z - 1 := by
        rw [hxz]
        simp
      have hgz : 1 ≤ st.gain z := by omega
      have hb := hB z h1 (fun h' => by cases h') hgz
      show Function.update st.gain z (st.gain z - 1) x ≤ st.top ∧
        x ∈ Function.update st.buckets (st.gain z - 1) (z :: st.buckets (st.gain z - 1))
          (Function.update st.gain z (st.gain z - 1) x)
      rw [hgx]
      have hb1 := hb.1
      refine ⟨by omega, ?_⟩
      rw [Function.update_apply, ite_eq_left rfl, hxz]
      simp
    · have hgx : Function.update st.gain z (st.gain z - 1) x = st.gain x := by
        simp [Function.update_apply, hxz]
      have hg1 : 1 ≤ Function.update st.gain z (st.gain z - 1) x := hg
      rw [hgx] at hg1
      obtain ⟨b1, b2⟩ := hB x hx' (fun h' => by cases h') hg1
      show Function.update st.gain z (st.gain z - 1) x ≤ st.top ∧
        x ∈ Function.update st.buckets (st.gain z - 1) (z :: st.buckets (st.gain z - 1))
          (Function.update st.gain z (st.gain z - 1) x)
      rw [hgx]
      refine ⟨b1, ?_⟩
      rw [Function.update_apply]
      split_ifs with h3
      · have h4 : x ∈ st.buckets (st.gain z - 1) := by
          rw [← h3]
          exact b2
        exact List.mem_cons_of_mem _ h4
      · exact b2
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro x hx _ hg
    have hx' : x ∉ st.sel := hx
    by_cases hxz : x = z
    · exfalso
      have hgx : Function.update st.gain z (st.gain z - 1) x = st.gain z - 1 := by
        rw [hxz]
        simp
      have hg1 : 1 ≤ Function.update st.gain z (st.gain z - 1) x := hg
      rw [hgx] at hg1
      exact h2 hg1
    · have hgx : Function.update st.gain z (st.gain z - 1) x = st.gain x := by
        simp [Function.update_apply, hxz]
      have hg1 : 1 ≤ Function.update st.gain z (st.gain z - 1) x := hg
      rw [hgx] at hg1
      obtain ⟨b1, b2⟩ := hB x hx' (fun h' => by cases h') hg1
      show Function.update st.gain z (st.gain z - 1) x ≤ st.top ∧
        x ∈ st.buckets (Function.update st.gain z (st.gain z - 1) x)
      rw [hgx]
      exact ⟨b1, b2⟩

theorem decLoop_inv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (zs : List V) (st st' : CovState V) (a : ℕ), decLoop zs st = (st', a) → zs.Nodup →
      CovSl G st zs → CovBex none st → CovL G st' ∧ CovBex none st' := by
  intro zs
  induction zs with
  | nil =>
    intro st st' a h _ hSl hB
    simp only [decLoop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨covSl_nil G _ hSl, hB⟩
  | cons z zs ih =>
    intro st st' a h hnd hSl hB
    simp only [decLoop] at h
    rcases h1 : decStep st z with ⟨s1, a1⟩
    rcases h2 : decLoop zs s1 with ⟨s2, a2⟩
    simp only [h1, h2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b1, b2, b3, _, _⟩ := decStep_spec st z s1 a1 h1
    have hg := decStep_gain st z s1 a1 h1
    have hB1 := decStep_B st z s1 a1 h1 hB
    have hnd' := List.nodup_cons.mp hnd
    have hSl1 : CovSl G s1 zs := by
      intro x hx
      have hx' : x ∉ st.sel := by
        rw [← b2]
        exact hx
      have e := hSl x hx'
      have eg := hg x
      rw [b3]
      by_cases hxz : x = z
      · have hxs : x ∉ zs := by
          rw [hxz]
          exact hnd'.1
        have hzs : z ∉ st.sel := by
          rw [← hxz]
          exact hx'
        have hmem : x ∈ z :: zs := by simp [hxz]
        rw [ite_eq_left hmem] at e
        rw [ite_eq_left ⟨hxz, hzs⟩] at eg
        rw [ite_eq_right hxs, eg]
        omega
      · rw [ite_eq_right (fun hc => hxz hc.1)] at eg
        by_cases hx2 : x ∈ zs
        · have hmem : x ∈ z :: zs := by simp [hx2]
          rw [ite_eq_left hmem] at e
          rw [ite_eq_left hx2, eg]
          exact e
        · have hmem : ¬ x ∈ z :: zs := by simp [hxz, hx2]
          rw [ite_eq_right hmem] at e
          rw [ite_eq_right hx2, eg]
          exact e
    exact ih s1 s2 a2 h2 hnd'.2 hSl1 hB1

/-- The number of undominated vertices of a closed neighbourhood when `w` leaves the undominated
set. -/
theorem card_filter_erase {V : Type*} [DecidableEq V] (A U : Finset V) (w : V) :
    (A.filter (fun x => x ∈ U.erase w)).card + (if w ∈ A ∧ w ∈ U then 1 else 0) =
      (A.filter (fun x => x ∈ U)).card := by
  by_cases h : w ∈ A ∧ w ∈ U
  · rw [ite_eq_left h]
    have hs : A.filter (fun x => x ∈ U.erase w) = (A.filter (fun x => x ∈ U)).erase w := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hs]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨h.1, h.2⟩)
  · rw [ite_eq_right h, add_zero]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro y hy
    rw [Finset.mem_erase]
    constructor
    · intro h'
      exact h'.2
    · intro hU
      refine ⟨?_, hU⟩
      intro hyw
      apply h
      rw [← hyw]
      exact ⟨hy, hU⟩

theorem wStep_inv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st : CovState V) (w : V) (st' : CovState V) (a : ℕ)
    (h : wStep G st w = (st', a)) (hw : w ∈ st.und) (hL : CovL G st) (hB : CovBex none st) :
    st'.sel = st.sel ∧ st'.top = st.top ∧ (∀ x, x ∈ st'.und ↔ x ∈ st.und ∧ x ≠ w) ∧
      CovL G st' ∧ CovBex none st' := by
  obtain ⟨b1, b2, b3, _, _⟩ := wStep_spec G st w st' a h
  have hSl : CovSl G ({ st with und := st.und.erase w } : CovState V) (cn G w).toList := by
    intro z hz
    have hz' : z ∉ st.sel := hz
    have e := hL z hz'
    have hc := card_filter_erase (cn G z) st.und w
    show ((cn G z).filter (fun x => x ∈ st.und.erase w)).card +
      (if z ∈ (cn G w).toList then 1 else 0) ≤ st.gain z
    by_cases hzw : z ∈ cn G w
    · have hwz : w ∈ cn G z := (mem_cn_comm G z w).mp hzw
      have hm : z ∈ (cn G w).toList := Finset.mem_toList.mpr hzw
      rw [ite_eq_left hm]
      rw [ite_eq_left ⟨hwz, hw⟩] at hc
      omega
    · have hwz : w ∉ cn G z := fun h' => hzw ((mem_cn_comm G z w).mpr h')
      have hm : z ∉ (cn G w).toList := fun h' => hzw (Finset.mem_toList.mp h')
      rw [ite_eq_right hm]
      rw [ite_eq_right (fun h' => hwz h'.1)] at hc
      omega
  have hB0 : CovBex none ({ st with und := st.und.erase w } : CovState V) :=
    fun z hz hex h1 => hB z hz hex h1
  have key : CovL G st' ∧ CovBex none st' := by
    unfold wStep at h
    rcases hd : decLoop (cn G w).toList { st with und := st.und.erase w } with ⟨s1, a1⟩
    simp only [hd, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact decLoop_inv G _ _ s1 a1 hd (Finset.nodup_toList _) hSl hB0
  refine ⟨b2, b1, ?_, key.1, key.2⟩
  intro x
  rw [b3, Finset.mem_erase]
  exact and_comm

theorem wLoop_inv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (ws : List V) (st st' : CovState V) (a : ℕ), wLoop G ws st = (st', a) → ws.Nodup →
      (∀ w ∈ ws, w ∈ st.und) → CovL G st → CovBex none st →
      st'.sel = st.sel ∧ st'.top = st.top ∧ (∀ x, x ∈ st'.und ↔ x ∈ st.und ∧ x ∉ ws) ∧
        CovL G st' ∧ CovBex none st' := by
  intro ws
  induction ws with
  | nil =>
    intro st st' a h _ _ hL hB
    simp only [wLoop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, fun x => by simp, hL, hB⟩
  | cons w ws ih =>
    intro st st' a h hnd hsub hL hB
    simp only [wLoop] at h
    rcases h1 : wStep G st w with ⟨s1, a1⟩
    rcases h2 : wLoop G ws s1 with ⟨s2, a2⟩
    simp only [h1, h2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b1, b2, b3, b4, b5⟩ := wStep_inv G st w s1 a1 h1 (hsub w (by simp)) hL hB
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ ws, x ∈ s1.und := by
      intro x hx
      rw [b3 x]
      refine ⟨hsub x (List.mem_cons_of_mem _ hx), ?_⟩
      intro hxw
      apply hnd'.1
      rw [← hxw]
      exact hx
    obtain ⟨c1, c2, c3, c4, c5⟩ := ih s1 s2 a2 h2 hnd'.2 hsub' b4 b5
    refine ⟨c1.trans b1, c2.trans b2, fun x => ?_, c4, c5⟩
    rw [c3 x, b3 x]
    simp only [List.mem_cons]
    tauto

theorem selectVertex_inv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) (sp st' : CovState V) (a : ℕ)
    (h : selectVertex G s sp = (st', a)) (hR : CovR G sp) (hL : CovL G sp)
    (hB : CovBex (some s) sp) :
    st'.sel = insert s sp.sel ∧ st'.top = sp.top ∧ CovR G st' ∧ CovL G st' ∧
      CovBex none st' := by
  unfold selectVertex at h
  rcases hw : wLoop G (newly G s sp.und) { sp with sel := insert s sp.sel } with ⟨s1, a1⟩
  simp only [hw, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hnd : (newly G s sp.und).Nodup := Finset.nodup_toList _
  have hmem : ∀ x, x ∈ newly G s sp.und ↔ x ∈ cn G s ∧ x ∈ sp.und := by
    intro x
    unfold newly
    rw [Finset.mem_toList, Finset.mem_filter]
  have hsub : ∀ w ∈ newly G s sp.und,
      w ∈ ({ sp with sel := insert s sp.sel } : CovState V).und :=
    fun w hw' => ((hmem w).mp hw').2
  have hL0 : CovL G ({ sp with sel := insert s sp.sel } : CovState V) := by
    intro z hz
    exact hL z (fun h' => hz (Finset.mem_insert_of_mem h'))
  have hB0 : CovBex none ({ sp with sel := insert s sp.sel } : CovState V) := by
    intro z hz _ h1
    have hz1 : z ∉ sp.sel := fun h' => hz (Finset.mem_insert_of_mem h')
    have hz2 : z ≠ s := by
      intro h'
      apply hz
      rw [h']
      exact Finset.mem_insert_self _ _
    exact hB z hz1 (fun h' => hz2 (Option.some.inj h').symm) h1
  obtain ⟨c1, c2, c3, c4, c5⟩ := wLoop_inv G _ _ _ _ hw hnd hsub hL0 hB0
  have c1' : s1.sel = insert s sp.sel := c1
  refine ⟨c1', c2, ?_, c4, c5⟩
  intro x
  have e1 : x ∈ s1.und ↔ x ∈ sp.und ∧ x ∉ newly G s sp.und := c3 x
  have e2 := hR x
  have e3 := hmem x
  have e4 : (x ∈ insert s sp.sel ∨ ∃ y ∈ insert s sp.sel, G.Adj y x) ↔
      ((x ∈ sp.sel ∨ ∃ y ∈ sp.sel, G.Adj y x) ∨ x ∈ cn G s) := by
    rw [mem_cn]
    simp only [Finset.mem_insert, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
  rw [c1', e1, e4, e3, e2]
  generalize (x ∈ sp.sel ∨ ∃ y ∈ sp.sel, G.Adj y x) = P
  generalize (x ∈ cn G s) = Q
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem coverRun_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (f : ℕ) (st : CovState V) (D : Finset V) (b : ℕ), coverRun G f st = (D, b) →
      CovR G st → CovL G st → CovBex none st → Fintype.card V < f + st.sel.card →
      IsDominating G D := by
  intro f
  induction f with
  | zero =>
    intro st D b h _ _ _ hc
    exfalso
    have := Finset.card_le_univ st.sel
    omega
  | succ f ih =>
    intro st D b h hR hL hB hc
    simp only [coverRun] at h
    by_cases hu : st.und = ∅
    · rw [ite_eq_left hu] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      unfold IsDominating
      intro v
      by_contra hv
      have hx := (hR v).mpr hv
      rw [hu] at hx
      simp at hx
    · rw [ite_eq_right hu] at h
      rcases hp : popNext (covPhi st + st.top + 1) st with ⟨o, sp, k⟩
      obtain ⟨a1, a2, a3, a4⟩ := popNext_inv _ st o sp k hp hB
      rw [hp] at h
      cases o with
      | none =>
        exfalso
        have hlt : covPhi st + st.top < covPhi st + st.top + 1 := Nat.lt_succ_self _
        have htop := popNext_none _ st sp k hp hlt
        obtain ⟨u, hu'⟩ := Finset.nonempty_iff_ne_empty.mpr hu
        have hus : u ∉ st.sel := fun hm => (hR u).mp hu' (Or.inl hm)
        have hcard : 1 ≤ ((cn G u).filter (fun x => x ∈ st.und)).card :=
          Finset.card_pos.mpr
            ⟨u, Finset.mem_filter.mpr ⟨(mem_cn G u u).mpr (Or.inl rfl), hu'⟩⟩
        have hg1 : 1 ≤ st.gain u := le_trans hcard (hL u hus)
        have hus' : u ∉ sp.sel := by
          rw [a2]
          exact hus
        have hb := a4 u hus' (fun h' => by cases h') (by rw [a1]; exact hg1)
        have h5 := hb.1
        rw [htop, a1] at h5
        omega
      | some s =>
        rcases hs : selectVertex G s sp with ⟨st', a⟩
        rcases hr : coverRun G f st' with ⟨D', b'⟩
        simp only [hs, hr, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        have hsn : s ∉ st.sel := (popNext_spec _ st (some s) sp k hp).2.2.2.1 s rfl
        have hsn' : s ∉ sp.sel := by
          rw [a2]
          exact hsn
        have hR' : CovR G sp := by
          intro x
          rw [a3, a2]
          exact hR x
        have hL' : CovL G sp := by
          intro z hz
          rw [a2] at hz
          have := hL z hz
          rw [a3, a1]
          exact this
        obtain ⟨d1, d2, d3, d4, d5⟩ := selectVertex_inv G s sp st' a hs hR' hL' a4
        have hcard : Fintype.card V < f + st'.sel.card := by
          rw [d1, Finset.card_insert_eq_ite, ite_eq_right hsn', a2]
          omega
        exact ih st' _ b' hr d3 d4 d5 hcard

/-- The initial state satisfies the invariants. -/
theorem covInit_R {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : CovR G (covInit G) := by
  intro x
  show x ∈ (Finset.univ : Finset V) ↔ ¬ (x ∈ (∅ : Finset V) ∨ ∃ y ∈ (∅ : Finset V), G.Adj y x)
  simp

theorem covInit_L {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : CovL G (covInit G) := by
  intro z _
  show ((cn G z).filter (fun x => x ∈ (Finset.univ : Finset V))).card ≤ G.degree z + 1
  calc ((cn G z).filter (fun x => x ∈ (Finset.univ : Finset V))).card ≤ (cn G z).card :=
        Finset.card_filter_le _ _
    _ ≤ G.degree z + 1 := cn_card_le G z

theorem covInit_B {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : CovBex none (covInit G) := by
  intro z _ _ _
  refine ⟨?_, ?_⟩
  · show G.degree z + 1 ≤ (Finset.univ : Finset V).sup (fun v => G.degree v + 1)
    exact Finset.le_sup (f := fun v => G.degree v + 1) (Finset.mem_univ z)
  · show z ∈ (Finset.univ : Finset V).toList.filter
      (fun v => decide (G.degree v + 1 = G.degree z + 1))
    exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ z), by simp⟩

/-- `maxCoverage` returns a dominating set. -/
theorem maxCoverage_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsDominating G (maxCoverage G).1 := by
  unfold maxCoverage
  rcases hr : coverRun G (Fintype.card V + 1) (covInit G) with ⟨D, b⟩
  simp only
  show IsDominating G (prune G D).1
  refine prune_dominating G D ?_
  refine coverRun_dominating G _ _ D b hr (covInit_R G) (covInit_L G) (covInit_B G) ?_
  show Fintype.card V < Fintype.card V + 1 + (∅ : Finset V).card
  rw [Finset.card_empty]
  omega

end Vega
