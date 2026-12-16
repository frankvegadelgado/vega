module

public import Mathlib
public import Vega.MeteredCover

@[expose] public section

/-!
# `union_reprune` as a metered program

`union_reprune` counts the votes of the candidate sets, takes the vertices with at least half of the
votes as seeds, completes them into a dominating set with `_complete`, and prunes.

`_complete` first selects each seed (it reads `N[seed]` and, for each undominated `y` there, marks `y`
dominated and decrements the gain of every vertex of `N[y]`). It then builds a bucket queue from the
gains and repeats: pop an entry; if its gain differs from the bucket's level, move the entry to the
bucket of its gain (dropping it when the gain is `0`); otherwise select the vertex.

A vertex has at most one entry. The queue is therefore the function `lvl : V → ℕ`, the bucket of the
entry of each vertex (`0` for none); which vertex of the top bucket is popped is left to the program
(the first one of a list) and the bound holds for every choice. The gain of an entry never exceeds
its level, so a stale pop strictly lowers the level of one vertex, and a selection removes the
entry. The potential is `∑ lvl`, plus `top`, plus `qq` (the sum of `deg v + 3` over the vertices with
an entry), plus `2 · pf`.
-/

namespace Vega

open Finset

structure CS (V : Type*) where
  lvl : V → ℕ
  top : ℕ
  gain : V → ℕ
  chosen : Finset V
  und : Finset V

/-- The sum of the levels. -/
noncomputable def psi {V : Type*} [Fintype V] (lvl : V → ℕ) : ℕ := ∑ v, lvl v

/-- The sum of `deg v + 3` over the vertices that have an entry. -/
noncomputable def qq {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lvl : V → ℕ) : ℕ :=
  ∑ v, (if 1 ≤ lvl v then G.degree v + 3 else 0)

/-- The gain of an entry does not exceed its level. -/
noncomputable def InvC {V : Type*} (st : CS V) : Prop := ∀ v, 1 ≤ st.lvl v → st.gain v ≤ st.lvl v

theorem sum_update_point {V : Type*} [DecidableEq V] [Fintype V] (F : V → ℕ → ℕ) (lvl : V → ℕ)
    (c : V) (x : ℕ) :
    ∑ v, F v (Function.update lvl c x v) + F c (lvl c) = ∑ v, F v (lvl v) + F c x := by
  have h1 : F c (Function.update lvl c x c) +
      ∑ v ∈ (Finset.univ : Finset V).erase c, F v (Function.update lvl c x v) =
      ∑ v, F v (Function.update lvl c x v) :=
    Finset.add_sum_erase (Finset.univ : Finset V) (fun v => F v (Function.update lvl c x v))
      (Finset.mem_univ c)
  have h2 : F c (lvl c) + ∑ v ∈ (Finset.univ : Finset V).erase c, F v (lvl v) =
      ∑ v, F v (lvl v) :=
    Finset.add_sum_erase (Finset.univ : Finset V) (fun v => F v (lvl v)) (Finset.mem_univ c)
  have h3 : ∑ v ∈ (Finset.univ : Finset V).erase c, F v (Function.update lvl c x v) =
      ∑ v ∈ (Finset.univ : Finset V).erase c, F v (lvl v) :=
    Finset.sum_congr rfl (fun v hv => by
      rw [Function.update_apply, ite_eq_right (Finset.ne_of_mem_erase hv)])
  have h4 : F c (Function.update lvl c x c) = F c x := by
    rw [Function.update_apply, ite_eq_left rfl]
  omega

theorem invC_update {V : Type*} [DecidableEq V] (st : CS V) (hinv : InvC st) (c : V) (x : ℕ)
    (hx : 1 ≤ x → st.gain c ≤ x) :
    InvC ({ st with lvl := Function.update st.lvl c x } : CS V) := by
  intro v hv
  change 1 ≤ Function.update st.lvl c x v at hv
  change st.gain v ≤ Function.update st.lvl c x v
  by_cases hvc : v = c
  · subst hvc
    rw [Function.update_apply, ite_eq_left rfl] at hv ⊢
    exact hx hv
  · rw [Function.update_apply, ite_eq_right hvc] at hv ⊢
    exact hinv v hv

theorem invC_mono {V : Type*} (st st' : CS V) (hinv : InvC st) (hl : st'.lvl = st.lvl)
    (hg : ∀ v, st'.gain v ≤ st.gain v) : InvC st' := by
  intro v hv
  rw [hl] at hv ⊢
  exact le_trans (hg v) (hinv v hv)

/-- The first vertex of the top bucket, if there is one. -/
noncomputable def bucketHead {V : Type*} [DecidableEq V] [Fintype V] (st : CS V) : Option V :=
  ((Finset.univ : Finset V).filter (fun v => st.lvl v = st.top)).toList.head?

theorem bucketHead_spec {V : Type*} [DecidableEq V] [Fintype V] (st : CS V) (c : V)
    (h : bucketHead st = some c) : st.lvl c = st.top := by
  unfold bucketHead at h
  have h1 := List.mem_of_mem_head? h
  rw [Finset.mem_toList, Finset.mem_filter] at h1
  exact h1.2

/-- Popping: one step for each iteration of the loop of the Python. An empty top bucket moves `top`
down; a stale entry moves to the bucket of its gain; a current entry is returned. -/
noncomputable def popC {V : Type*} [DecidableEq V] [Fintype V] : ℕ → CS V → Option V × CS V × ℕ
  | 0, st => (none, st, 0)
  | fuel + 1, st =>
    if st.top = 0 then (none, st, 1)
    else
      match bucketHead st with
      | none =>
        match popC fuel { st with top := st.top - 1 } with
        | (o, sp, k) => (o, sp, k + 1)
      | some c =>
        if st.gain c ≠ st.top then
          match popC fuel { st with lvl := Function.update st.lvl c (st.gain c) } with
          | (o, sp, k) => (o, sp, k + 1)
        else (some c, { st with lvl := Function.update st.lvl c 0 }, 1)

theorem popC_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (fuel : ℕ) (st : CS V) (o : Option V) (sp : CS V) (k : ℕ), InvC st →
      popC fuel st = (o, sp, k) →
      sp.top ≤ st.top ∧ sp.gain = st.gain ∧ sp.und = st.und ∧ InvC sp ∧
      (∀ s, o = some s → qq G sp.lvl + (G.degree s + 3) ≤ qq G st.lvl) ∧
      qq G sp.lvl ≤ qq G st.lvl ∧
      k + psi sp.lvl ≤ psi st.lvl + (st.top - sp.top) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st o sp k hinv h
    simp only [popC, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨le_refl _, rfl, rfl, hinv, ?_, le_refl _, ?_⟩
    · intro s hs
      cases hs
    · omega
  | succ f ih =>
    intro st o sp k hinv h
    simp only [popC] at h
    by_cases h0 : st.top = 0
    · rw [ite_eq_left h0] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨le_refl _, rfl, rfl, hinv, ?_, le_refl _, ?_⟩
      · intro s hs
        cases hs
      · omega
    · rw [ite_eq_right h0] at h
      rcases hb : bucketHead st with _ | c
      · simp only [hb] at h
        rcases hr : popC f { st with top := st.top - 1 } with ⟨o', sp', k'⟩
        simp only [hr, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hinv' : InvC ({ st with top := st.top - 1 } : CS V) := fun v hv => hinv v hv
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih _ _ _ _ hinv' hr
        have a1' : sp'.top ≤ st.top - 1 := a1
        have a2' : sp'.gain = st.gain := a2
        have a3' : sp'.und = st.und := a3
        have a5' : ∀ s, o' = some s → qq G sp'.lvl + (G.degree s + 3) ≤ qq G st.lvl := a5
        have a6' : qq G sp'.lvl ≤ qq G st.lvl := a6
        have a7' : k' + psi sp'.lvl ≤ psi st.lvl + (st.top - 1 - sp'.top) + 1 := a7
        exact ⟨by omega, a2', a3', a4, a5', a6', by omega⟩
      · simp only [hb] at h
        have hl := bucketHead_spec st c hb
        have h1 : 1 ≤ st.lvl c := by
          rw [hl]
          omega
        have hps : psi (Function.update st.lvl c (st.gain c)) + st.lvl c =
            psi st.lvl + st.gain c :=
          sum_update_point (fun _ l => l) st.lvl c (st.gain c)
        have hqq : qq G (Function.update st.lvl c (st.gain c)) +
            (if 1 ≤ st.lvl c then G.degree c + 3 else 0) =
            qq G st.lvl + (if 1 ≤ st.gain c then G.degree c + 3 else 0) :=
          sum_update_point (fun v l => if 1 ≤ l then G.degree v + 3 else 0) st.lvl c (st.gain c)
        by_cases hs : st.gain c ≠ st.top
        · rw [ite_eq_left hs] at h
          rcases hr : popC f { st with lvl := Function.update st.lvl c (st.gain c) } with
            ⟨o', sp', k'⟩
          simp only [hr, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hinv2 : InvC ({ st with lvl := Function.update st.lvl c (st.gain c) } : CS V) :=
            invC_update st hinv c (st.gain c) (fun _ => le_refl _)
          obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih _ _ _ _ hinv2 hr
          have a1' : sp'.top ≤ st.top := a1
          have a2' : sp'.gain = st.gain := a2
          have a3' : sp'.und = st.und := a3
          have a5' : ∀ s, o' = some s →
              qq G sp'.lvl + (G.degree s + 3) ≤ qq G (Function.update st.lvl c (st.gain c)) := a5
          have a6' : qq G sp'.lvl ≤ qq G (Function.update st.lvl c (st.gain c)) := a6
          have a7' : k' + psi sp'.lvl ≤ psi (Function.update st.lvl c (st.gain c)) +
              (st.top - sp'.top) + 1 := a7
          have hlt : st.gain c < st.top := by
            have := hinv c h1
            rw [hl] at this
            omega
          have hqle : (if 1 ≤ st.gain c then G.degree c + 3 else 0) ≤ G.degree c + 3 := by
            split_ifs <;> omega
          rw [ite_eq_left h1] at hqq
          have hqd : qq G (Function.update st.lvl c (st.gain c)) ≤ qq G st.lvl := by omega
          exact ⟨a1', a2', a3', a4, fun s hs' => by have := a5' s hs'; omega,
            by omega, by omega⟩
        · rw [ite_eq_right hs] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hs' : st.gain c = st.top := by
            by_contra hne
            exact hs hne
          have hinv2 : InvC ({ st with lvl := Function.update st.lvl c 0 } : CS V) :=
            invC_update st hinv c 0 (fun h => absurd h (by omega))
          have hps0 : psi (Function.update st.lvl c 0) + st.lvl c = psi st.lvl + 0 :=
            sum_update_point (fun _ l => l) st.lvl c 0
          have hqq0 : qq G (Function.update st.lvl c 0) +
              (if 1 ≤ st.lvl c then G.degree c + 3 else 0) =
              qq G st.lvl + (if 1 ≤ 0 then G.degree c + 3 else 0) :=
            sum_update_point (fun v l => if 1 ≤ l then G.degree v + 3 else 0) st.lvl c 0
          rw [ite_eq_left h1, ite_eq_right (show ¬ (1 ≤ 0) by omega)] at hqq0
          refine ⟨le_refl _, rfl, rfl, hinv2, ?_, ?_, ?_⟩
          · intro s hs2
            have hcs : c = s := Option.some.inj hs2
            rw [← hcs]
            show qq G (Function.update st.lvl c 0) + (G.degree c + 3) ≤ qq G st.lvl
            omega
          · show qq G (Function.update st.lvl c 0) ≤ qq G st.lvl
            omega
          · show 1 + psi (Function.update st.lvl c 0) ≤ psi st.lvl + (st.top - st.top) + 1
            omega

/-- The gain of `z` drops by one (one step). -/
noncomputable def decLoopC {V : Type*} [DecidableEq V] : List V → CS V → CS V × ℕ
  | [], st => (st, 0)
  | z :: zs, st =>
    match decLoopC zs { st with gain := Function.update st.gain z (st.gain z - 1) } with
    | (st', a) => (st', a + 1)

theorem decLoopC_spec {V : Type*} [DecidableEq V] :
    ∀ (zs : List V) (st st' : CS V) (a : ℕ), decLoopC zs st = (st', a) →
      st'.lvl = st.lvl ∧ st'.top = st.top ∧ st'.und = st.und ∧
        (∀ v, st'.gain v ≤ st.gain v) ∧ a = zs.length := by
  intro zs
  induction zs with
  | nil =>
    intro st st' a h
    simp only [decLoopC, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun v => le_refl _, by simp⟩
  | cons z zs ih =>
    intro st st' a h
    simp only [decLoopC] at h
    rcases hr : decLoopC zs { st with gain := Function.update st.gain z (st.gain z - 1) } with
      ⟨s1, a1⟩
    simp only [hr, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b1, b2, b3, b4, b5⟩ := ih _ s1 a1 hr
    refine ⟨b1, b2, b3, ?_, ?_⟩
    · intro v
      have h1 := b4 v
      have h2 : Function.update st.gain z (st.gain z - 1) v ≤ st.gain v := by
        rw [Function.update_apply]
        split_ifs with h
        · subst h
          omega
        · exact le_refl _
      exact le_trans h1 h2
    · simp only [List.length_cons]
      omega

/-- A newly dominated vertex `w`: it leaves the undominated set; its closed neighbourhood is read
(`deg w + 1`) and the gain of each vertex of it drops. -/
noncomputable def wStepC {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : CS V) (w : V) : CS V × ℕ :=
  match decLoopC (cn G w).toList { st with und := st.und.erase w } with
  | (st', a) => (st', a + (G.degree w + 1))

theorem wStepC_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st st' : CS V) (w : V) (a : ℕ) (h : wStepC G st w = (st', a)) :
    st'.lvl = st.lvl ∧ st'.top = st.top ∧ st'.und = st.und.erase w ∧
      (∀ v, st'.gain v ≤ st.gain v) ∧ a ≤ 2 * (G.degree w + 1) := by
  unfold wStepC at h
  rcases hd : decLoopC (cn G w).toList { st with und := st.und.erase w } with ⟨s1, a1⟩
  simp only [hd, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨b1, b2, b3, b4, b5⟩ := decLoopC_spec _ _ s1 a1 hd
  have hl : (cn G w).toList.length ≤ G.degree w + 1 := by
    rw [Finset.length_toList]
    exact cn_card_le G w
  refine ⟨b1, b2, b3, b4, ?_⟩
  omega

noncomputable def wLoopC {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → CS V → CS V × ℕ
  | [], st => (st, 0)
  | w :: ws, st =>
    match wStepC G st w with
    | (st', a) =>
      match wLoopC G ws st' with
      | (st'', b) => (st'', a + b)

theorem wLoopC_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (ws : List V) (st st' : CS V) (a : ℕ), wLoopC G ws st = (st', a) → ws.Nodup →
      (∀ w ∈ ws, w ∈ st.und) →
      st'.lvl = st.lvl ∧ st'.top = st.top ∧ (∀ v, st'.gain v ≤ st.gain v) ∧
        a ≤ 2 * (ws.map (fun w => G.degree w + 1)).sum ∧
        pf G st'.und + (ws.map (fun w => G.degree w + 1)).sum ≤ pf G st.und := by
  intro ws
  induction ws with
  | nil =>
    intro st st' a h _ _
    simp only [wLoopC, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, fun v => le_refl _, by simp, by simp⟩
  | cons w ws ih =>
    intro st st' a h hnd hsub
    simp only [wLoopC] at h
    rcases h1 : wStepC G st w with ⟨s1, a1⟩
    rcases h2 : wLoopC G ws s1 with ⟨s2, a2⟩
    simp only [h1, h2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hw : w ∈ st.und := hsub w (by simp)
    obtain ⟨b1, b2, b3, b4, b5⟩ := wStepC_spec G st s1 w a1 h1
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ ws, x ∈ s1.und := by
      intro x hx
      rw [b3]
      exact Finset.mem_erase.mpr ⟨fun hxw => hnd'.1 (hxw ▸ hx), hsub x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := ih s1 s2 a2 h2 hnd'.2 hsub'
    have hp := pf_erase G st.und w hw
    rw [b3] at c5
    simp only [List.map_cons, List.sum_cons]
    refine ⟨c1.trans b1, c2.trans b2, fun v => le_trans (c3 v) (b4 v), by omega, by omega⟩

/-- Selecting `s` (a seed or a popped vertex): it joins the chosen set, `N[s]` is read, and each
undominated vertex of it is processed. -/
noncomputable def selectC {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (sp : CS V) : CS V × ℕ :=
  match wLoopC G (newly G s sp.und) { sp with chosen := insert s sp.chosen } with
  | (st', a) => (st', a + (G.degree s + 1))

theorem selectC_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) (sp st' : CS V) (a : ℕ) (h : selectC G s sp = (st', a)) :
    st'.lvl = sp.lvl ∧ st'.top = sp.top ∧ (∀ v, st'.gain v ≤ sp.gain v) ∧
      a + 2 * pf G st'.und ≤ 2 * pf G sp.und + (G.degree s + 1) := by
  unfold selectC at h
  rcases hw : wLoopC G (newly G s sp.und) { sp with chosen := insert s sp.chosen } with ⟨s1, a1⟩
  simp only [hw, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hnd : (newly G s sp.und).Nodup := Finset.nodup_toList _
  have hsub : ∀ w ∈ newly G s sp.und,
      w ∈ ({ sp with chosen := insert s sp.chosen } : CS V).und := by
    intro w hw'
    unfold newly at hw'
    rw [Finset.mem_toList, Finset.mem_filter] at hw'
    exact hw'.2
  obtain ⟨b1, b2, b3, b4, b5⟩ := wLoopC_spec G _ _ s1 a1 hw hnd hsub
  have hpf : pf G ({ sp with chosen := insert s sp.chosen } : CS V).und = pf G sp.und := rfl
  refine ⟨b1, b2, b3, ?_⟩
  omega

/-- The seeds, one after the other. -/
noncomputable def seedLoop {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → CS V → CS V × ℕ
  | [], st => (st, 0)
  | s :: ss, st =>
    match selectC G s st with
    | (st', a) =>
      match seedLoop G ss st' with
      | (st'', b) => (st'', a + b)

theorem seedLoop_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (ss : List V) (st st' : CS V) (a : ℕ), seedLoop G ss st = (st', a) →
      st'.lvl = st.lvl ∧ st'.top = st.top ∧ (∀ v, st'.gain v ≤ st.gain v) ∧
        a + 2 * pf G st'.und ≤ 2 * pf G st.und + (ss.map (fun v => G.degree v + 1)).sum := by
  intro ss
  induction ss with
  | nil =>
    intro st st' a h
    simp only [seedLoop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, fun v => le_refl _, by simp⟩
  | cons s ss ih =>
    intro st st' a h
    simp only [seedLoop] at h
    rcases h1 : selectC G s st with ⟨s1, a1⟩
    rcases h2 : seedLoop G ss s1 with ⟨s2, a2⟩
    simp only [h1, h2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b1, b2, b3, b4⟩ := selectC_spec G s st s1 a1 h1
    obtain ⟨c1, c2, c3, c4⟩ := ih s1 s2 a2 h2
    simp only [List.map_cons, List.sum_cons]
    refine ⟨c1.trans b1, c2.trans b2, fun v => le_trans (c3 v) (b3 v), by omega⟩

/-- The rounds of the queue, with fuel. -/
noncomputable def complRun {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → CS V → Finset V × ℕ
  | 0, st => (st.chosen, 0)
  | f + 1, st =>
    if st.und = ∅ then (st.chosen, 1)
    else
      match popC (psi st.lvl + st.top + 1) st with
      | (none, sp, k) => (sp.chosen, k + 1)
      | (some s, sp, k) =>
        match selectC G s sp with
        | (st', a) =>
          match complRun G f st', st' with
          | (D, b), _ => (D, b + k + a + 1)

/-- The rounds take at most `∑ lvl + top + qq + 2 pf + 2` steps. -/
theorem complRun_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (f : ℕ) (st : CS V) (D : Finset V) (b : ℕ), InvC st → complRun G f st = (D, b) →
      b ≤ psi st.lvl + st.top + qq G st.lvl + 2 * pf G st.und + 2 := by
  intro f
  induction f with
  | zero =>
    intro st D b _ h
    simp only [complRun, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    omega
  | succ f ih =>
    intro st D b hinv h
    simp only [complRun] at h
    by_cases hu : st.und = ∅
    · rw [ite_eq_left hu] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      omega
    · rw [ite_eq_right hu] at h
      rcases hp : popC (psi st.lvl + st.top + 1) st with ⟨o, sp, k⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := popC_spec G _ st o sp k hinv hp
      rw [hp] at h
      cases o with
      | none =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        omega
      | some s =>
        rcases hs : selectC G s sp with ⟨st', a⟩
        rcases hr : complRun G f st' with ⟨D', b'⟩
        simp only [hs, hr, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        obtain ⟨c1, c2, c3, c4⟩ := selectC_spec G s sp st' a hs
        have hinv' : InvC st' := invC_mono sp st' a4 c1 c3
        have ih' := ih st' D' b' hinv' hr
        have hq := a5 s rfl
        have hpsi : psi st'.lvl = psi sp.lvl := by rw [c1]
        have hqq : qq G st'.lvl = qq G sp.lvl := by rw [c1]
        have hpu : pf G sp.und = pf G st.und := by rw [a3]
        rw [c2, hpsi, hqq] at ih'
        omega

/-- The initial state of `_complete`: gains `deg v + 1`, nothing chosen, everything undominated. -/
noncomputable def csInit {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    CS V where
  lvl := fun _ => 0
  top := 0
  gain := fun v => G.degree v + 1
  chosen := ∅
  und := Finset.univ

/-- After the seeds, the queue is built from the gains. -/
noncomputable def toQueue {V : Type*} [DecidableEq V] [Fintype V] (st : CS V) : CS V :=
  { st with lvl := st.gain, top := (Finset.univ : Finset V).sup st.gain }

/-- The votes of a vertex. -/
noncomputable def votes {V : Type*} [DecidableEq V] (cands : List (Finset V)) (v : V) : ℕ :=
  (cands.filter (fun c => v ∈ c)).length

/-- The seeds: the vertices with at least half of the votes. -/
noncomputable def seedList {V : Type*} [DecidableEq V] [Fintype V] (cands : List (Finset V)) : List V :=
  ((Finset.univ : Finset V).filter (fun v => (cands.length + 1) / 2 ≤ votes cands v)).toList

/-- `_complete`: the table of gains (`n`), the seeds, the buckets (`n + top + 1`), and the rounds. -/
noncomputable def completeSeeds {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seeds : List V) : Finset V × ℕ :=
  match seedLoop G seeds (csInit G) with
  | (st1, a1) =>
    match complRun G (Fintype.card V + 1) (toQueue st1), toQueue st1 with
    | (D, b), _ => (D, Fintype.card V + a1 + (Fintype.card V + (toQueue st1).top + 1) + b)

/-- `union_reprune`: the votes (`∑ |c| + n`), `_complete`, and the pruning. -/
noncomputable def unionReprune {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cands : List (Finset V)) : Finset V × ℕ :=
  ((prune G (completeSeeds G (seedList cands)).1).1,
    (cands.map Finset.card).sum + Fintype.card V + (completeSeeds G (seedList cands)).2 +
      (prune G (completeSeeds G (seedList cands)).1).2)

theorem seeds_sum_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (seeds : List V) (hnd : seeds.Nodup) :
    (seeds.map (fun v => G.degree v + 1)).sum ≤ 2 * G.edgeFinset.card + Fintype.card V := by
  have h := List.sum_toFinset (fun v => G.degree v + 1) hnd
  rw [← h]
  exact sum_closed_le G seeds.toFinset

/-- `_complete` takes at most `11 n + 10 m + 3` steps. -/
theorem completeSeeds_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (seeds : List V) (hnd : seeds.Nodup) (D : Finset V) (c : ℕ)
    (h : completeSeeds G seeds = (D, c)) :
    c ≤ 11 * Fintype.card V + 10 * G.edgeFinset.card + 3 := by
  unfold completeSeeds at h
  rcases h1 : seedLoop G seeds (csInit G) with ⟨st1, a1⟩
  rcases h2 : complRun G (Fintype.card V + 1) (toQueue st1) with ⟨D', b⟩
  simp only [h1, h2, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨s1, s2, s3, s4⟩ := seedLoop_spec G seeds (csInit G) st1 a1 h1
  have hsd := sum_degree_succ G
  have hpf0 : pf G (csInit G).und = 2 * G.edgeFinset.card + Fintype.card V := by
    show pf G Finset.univ = _
    unfold pf
    exact hsd
  have hS := seeds_sum_le G seeds hnd
  have hpf1 : pf G st1.und ≤ 2 * G.edgeFinset.card + Fintype.card V := by
    have h' := Finset.sum_le_sum_of_subset (f := fun w => G.degree w + 1)
      (Finset.subset_univ st1.und)
    unfold pf
    omega
  have hgb : ∀ v, st1.gain v ≤ G.degree v + 1 := fun v => s3 v
  have hinvq : InvC (toQueue st1) := fun v _ => le_refl _
  have hb := complRun_steps_le G _ (toQueue st1) D' b hinvq h2
  have hpsi : psi (toQueue st1).lvl ≤ 2 * G.edgeFinset.card + Fintype.card V := by
    show ∑ v, st1.gain v ≤ _
    have h' := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hgb v)
    omega
  have hqq : qq G (toQueue st1).lvl ≤ 2 * G.edgeFinset.card + 3 * Fintype.card V := by
    show ∑ v, (if 1 ≤ st1.gain v then G.degree v + 3 else 0) ≤ _
    have e : ∑ v : V, (G.degree v + 3) = (∑ v : V, (G.degree v + 1)) + ∑ v : V, 2 := by
      rw [← Finset.sum_add_distrib]
    have h' : ∑ v : V, (if 1 ≤ st1.gain v then G.degree v + 3 else 0) ≤
        ∑ v : V, (G.degree v + 3) :=
      Finset.sum_le_sum (fun v _ => by split_ifs <;> omega)
    rw [e, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h'
    omega
  have htop : (toQueue st1).top ≤ Fintype.card V := by
    show (Finset.univ : Finset V).sup st1.gain ≤ _
    refine Finset.sup_le (fun v _ => ?_)
    have h3 := G.degree_lt_card_verts v
    have h4 := hgb v
    omega
  have hpfq : pf G (toQueue st1).und = pf G st1.und := rfl
  omega

/-- `union_reprune` takes at most `(s + 16) n + 18 m + 3` steps for `s` candidates. -/
theorem unionReprune_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cands : List (Finset V)) :
    (unionReprune G cands).2 ≤ cands.length * Fintype.card V + 16 * Fintype.card V +
      18 * G.edgeFinset.card + 3 := by
  unfold unionReprune
  rcases hc : completeSeeds G (seedList cands) with ⟨D, c⟩
  simp only
  have hnd : (seedList cands).Nodup := by
    unfold seedList
    exact Finset.nodup_toList _
  have h1 := completeSeeds_steps_le G _ hnd D c hc
  have h2 := prune_steps_le G D
  have hsum : (cands.map Finset.card).sum ≤ cands.length * Fintype.card V := by
    have h := List.sum_le_length_nsmul (cands.map Finset.card) (Fintype.card V) (fun x hx => by
      obtain ⟨c', _, rfl⟩ := List.mem_map.mp hx
      exact Finset.card_le_univ c')
    simpa using h
  omega

end Vega
