module

public import Mathlib
public import Vega.MeteredSeeds

@[expose] public section

/-!
# `max_coverage` as a metered program

`greedy_max_coverage_dominating_set` keeps, for each vertex, its gain (the number of undominated
vertices of its closed neighbourhood) and a bucket queue keyed by gain, with lazy deletion: when a
gain drops, a fresh entry is pushed into the lower bucket, and a stale entry is discarded when popped.
The pointer `top` to the highest bucket only moves down.

Here the queue is the function `buckets : ℕ → List V`, and the program is `coverRun`, a loop of
rounds. Each round pops entries until one is current (`popNext`), selects its vertex, and for every
vertex `w` that the selection newly dominates reads `N[w]` and decrements the gain of each unselected
`z ∈ N[w]`, pushing a fresh entry when the gain stays positive.

The steps are charged one for each entry popped, one for each move of `top`, `deg s + 1` for reading
`N[s]`, and for each newly dominated `w` two for each `z ∈ N[w]` (the read and the push) and one for
the test of `w`. The bound is proved by a potential, the sum of

* `covPhi`, the number of entries in the buckets at or below `top`,
* `top`,
* `qf`, the sum of `deg v + 3` over the unselected vertices,
* `4 · pf`, four times the sum of `deg w + 1` over the undominated vertices,

which is at least the steps still to come. The initial table of gains, the maximum, the buckets and
the set of undominated vertices are charged `5 n + 1`.
-/

namespace Vega

open Finset

theorem cn_card_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (cn G v).card ≤ G.degree v + 1 := by
  unfold cn
  calc (insert v (G.neighborFinset v)).card ≤ (G.neighborFinset v).card + 1 :=
        Finset.card_insert_le _ _
    _ = G.degree v + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]

/-- The state of the queue: the buckets, the pointer, the gains, the selected and the undominated
vertices. -/
structure CovState (V : Type*) where
  buckets : ℕ → List V
  top : ℕ
  gain : V → ℕ
  sel : Finset V
  und : Finset V

/-- The entries in the buckets at or below the pointer. -/
noncomputable def covPhi {V : Type*} (st : CovState V) : ℕ :=
  ∑ i ∈ Finset.range (st.top + 1), (st.buckets i).length

/-- The sum of `deg v + 3` over the unselected vertices. -/
noncomputable def qf {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (sel : Finset V) : ℕ :=
  ∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ sel), (G.degree v + 3)

/-- The sum of `deg w + 1` over the undominated vertices. -/
noncomputable def pf {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (und : Finset V) : ℕ :=
  ∑ w ∈ und, (G.degree w + 1)

theorem covPhi_dec_top {V : Type*} (st : CovState V) (h0 : st.top ≠ 0)
    (hb : st.buckets st.top = []) :
    covPhi { st with top := st.top - 1 } = covPhi st := by
  have h1 : st.top - 1 + 1 = st.top := by omega
  unfold covPhi
  dsimp only
  rw [h1, Finset.sum_range_succ, hb]
  all_goals simp

theorem covPhi_pop {V : Type*} [DecidableEq V] (st : CovState V) (c : V) (rest : List V)
    (hb : st.buckets st.top = c :: rest) :
    covPhi { st with buckets := Function.update st.buckets st.top rest } + 1 = covPhi st := by
  have h1 : ∑ i ∈ Finset.range st.top, (Function.update st.buckets st.top rest i).length
      = ∑ i ∈ Finset.range st.top, (st.buckets i).length :=
    Finset.sum_congr rfl (fun i hi => by
      rw [Function.update_apply, ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hi))])
  unfold covPhi
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h1, Function.update_apply, ite_eq_left rfl, hb]
  all_goals (simp only [List.length_cons]; omega)

theorem covPhi_push {V : Type*} [DecidableEq V] (st st' : CovState V) (g : ℕ) (z : V)
    (ht : st'.top = st.top)
    (hb : st'.buckets = Function.update st.buckets g (z :: st.buckets g)) :
    covPhi st' ≤ covPhi st + 1 := by
  unfold covPhi
  rw [ht, hb]
  have h1 : ∀ i, (Function.update st.buckets g (z :: st.buckets g) i).length ≤
      (st.buckets i).length + (if i = g then 1 else 0) := by
    intro i
    rw [Function.update_apply]
    by_cases h : i = g
    · subst h
      simp
    · simp [h]
  have h2 : ∑ i ∈ Finset.range (st.top + 1), (if i = g then 1 else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  calc ∑ i ∈ Finset.range (st.top + 1),
        (Function.update st.buckets g (z :: st.buckets g) i).length
      ≤ ∑ i ∈ Finset.range (st.top + 1), ((st.buckets i).length + (if i = g then 1 else 0)) :=
        Finset.sum_le_sum (fun i _ => h1 i)
    _ = ∑ i ∈ Finset.range (st.top + 1), (st.buckets i).length +
        ∑ i ∈ Finset.range (st.top + 1), (if i = g then 1 else 0) := Finset.sum_add_distrib
    _ ≤ _ := by omega

/-- Popping: entries are removed from the bucket at `top` until one is current (not selected and with
gain equal to `top`); an empty bucket moves `top` down. Each popped entry and each move is one step. -/
noncomputable def popNext {V : Type*} [DecidableEq V] : ℕ → CovState V → Option V × CovState V × ℕ
  | 0, st => (none, st, 0)
  | fuel + 1, st =>
    if st.top = 0 then (none, st, 1)
    else
      match st.buckets st.top with
      | [] =>
        match popNext fuel { st with top := st.top - 1 } with
        | (o, sp, k) => (o, sp, k + 1)
      | c :: rest =>
        if c ∈ st.sel ∨ st.gain c ≠ st.top then
          match popNext fuel { st with buckets := Function.update st.buckets st.top rest } with
          | (o, sp, k) => (o, sp, k + 1)
        else (some c, { st with buckets := Function.update st.buckets st.top rest }, 1)

/-- The steps of a pop plus the entries left are at most the entries before plus the distance `top`
moved, plus one; the pointer does not rise; the selected and undominated sets are unchanged; a vertex
returned is not selected. -/
theorem popNext_spec {V : Type*} [DecidableEq V] :
    ∀ (fuel : ℕ) (st : CovState V) (o : Option V) (sp : CovState V) (k : ℕ),
      popNext fuel st = (o, sp, k) →
      sp.top ≤ st.top ∧ sp.sel = st.sel ∧ sp.und = st.und ∧ (∀ s, o = some s → s ∉ st.sel) ∧
      k + covPhi sp ≤ covPhi st + (st.top - sp.top) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st o sp k h
    simp only [popNext, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨le_refl _, rfl, rfl, ?_, ?_⟩
    · intro s hs
      cases hs
    · omega
  | succ f ih =>
    intro st o sp k h
    simp only [popNext] at h
    by_cases h0 : st.top = 0
    · rw [ite_eq_left h0] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨le_refl _, rfl, rfl, ?_, ?_⟩
      · intro s hs
        cases hs
      · omega
    · rw [ite_eq_right h0] at h
      rcases hb : st.buckets st.top with _ | ⟨c, rest⟩
      · simp only [hb] at h
        rcases hr : popNext f { st with top := st.top - 1 } with ⟨o', sp', k'⟩
        simp only [hr, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨a1, a2, a3, a4, a5⟩ := ih _ _ _ _ hr
        have a1' : sp'.top ≤ st.top - 1 := a1
        have a2' : sp'.sel = st.sel := a2
        have a3' : sp'.und = st.und := a3
        have a4' : ∀ s, o' = some s → s ∉ st.sel := a4
        have a5' : k' + covPhi sp' ≤ covPhi { st with top := st.top - 1 } +
            (st.top - 1 - sp'.top) + 1 := a5
        have hp := covPhi_dec_top st h0 hb
        refine ⟨by omega, a2', a3', a4', by omega⟩
      · simp only [hb] at h
        have hp := covPhi_pop st c rest hb
        by_cases hc : c ∈ st.sel ∨ st.gain c ≠ st.top
        · rw [ite_eq_left hc] at h
          rcases hr : popNext f { st with buckets := Function.update st.buckets st.top rest } with
            ⟨o', sp', k'⟩
          simp only [hr, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨a1, a2, a3, a4, a5⟩ := ih _ _ _ _ hr
          have a1' : sp'.top ≤ st.top := a1
          have a2' : sp'.sel = st.sel := a2
          have a3' : sp'.und = st.und := a3
          have a4' : ∀ s, o' = some s → s ∉ st.sel := a4
          have a5' : k' + covPhi sp' ≤
              covPhi { st with buckets := Function.update st.buckets st.top rest } +
              (st.top - sp'.top) + 1 := a5
          exact ⟨a1', a2', a3', a4', by omega⟩
        · rw [ite_eq_right hc] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hc' : c ∉ st.sel ∧ st.gain c = st.top := by
            push Not at hc
            exact hc
          refine ⟨le_refl _, rfl, rfl, ?_, ?_⟩
          · intro s hs
            cases hs
            exact hc'.1
          · show 1 + covPhi { st with buckets := Function.update st.buckets st.top rest } ≤
              covPhi st + (st.top - st.top) + 1
            omega

/-- One decrement of the gain of `z` after a vertex of its neighbourhood became dominated: a selected
`z` is skipped (one step); otherwise the gain drops, and a fresh entry is pushed into the lower bucket
when the gain stays positive (two steps). -/
noncomputable def decStep {V : Type*} [DecidableEq V] (st : CovState V) (z : V) : CovState V × ℕ :=
  if z ∈ st.sel then (st, 1)
  else if 1 ≤ st.gain z - 1 then
    ({ st with gain := Function.update st.gain z (st.gain z - 1),
               buckets := Function.update st.buckets (st.gain z - 1)
                 (z :: st.buckets (st.gain z - 1)) }, 2)
  else ({ st with gain := Function.update st.gain z (st.gain z - 1) }, 2)

theorem decStep_spec {V : Type*} [DecidableEq V] (st : CovState V) (z : V) (st' : CovState V)
    (a : ℕ) (h : decStep st z = (st', a)) :
    st'.top = st.top ∧ st'.sel = st.sel ∧ st'.und = st.und ∧ a ≤ 2 ∧
      covPhi st' ≤ covPhi st + 1 := by
  unfold decStep at h
  split_ifs at h with h1 h2
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, by omega, by omega⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, le_refl _, covPhi_push st _ (st.gain z - 1) z rfl rfl⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, le_refl _, Nat.le_succ_of_le (Nat.le_refl _)⟩

/-- The decrements over a list of vertices. -/
noncomputable def decLoop {V : Type*} [DecidableEq V] : List V → CovState V → CovState V × ℕ
  | [], st => (st, 0)
  | z :: zs, st =>
    match decStep st z with
    | (st', a) =>
      match decLoop zs st' with
      | (st'', b) => (st'', a + b)

theorem decLoop_spec {V : Type*} [DecidableEq V] :
    ∀ (zs : List V) (st st' : CovState V) (a : ℕ), decLoop zs st = (st', a) →
      st'.top = st.top ∧ st'.sel = st.sel ∧ st'.und = st.und ∧ a ≤ 2 * zs.length ∧
        covPhi st' ≤ covPhi st + zs.length := by
  intro zs
  induction zs with
  | nil =>
    intro st st' a h
    simp only [decLoop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, by simp, by simp⟩
  | cons z zs ih =>
    intro st st' a h
    simp only [decLoop] at h
    rcases h1 : decStep st z with ⟨s1, a1⟩
    rcases h2 : decLoop zs s1 with ⟨s2, a2⟩
    simp only [h1, h2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b1, b2, b3, b4, b5⟩ := decStep_spec st z s1 a1 h1
    obtain ⟨c1, c2, c3, c4, c5⟩ := ih s1 s2 a2 h2
    refine ⟨c1.trans b1, c2.trans b2, c3.trans b3, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      omega

theorem pf_erase {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (und : Finset V) (w : V) (hw : w ∈ und) :
    pf G (und.erase w) + (G.degree w + 1) = pf G und := by
  unfold pf
  rw [add_comm]
  exact Finset.add_sum_erase und (fun w => G.degree w + 1) hw

/-- A vertex `w` that has just become dominated: it leaves the undominated set, its closed
neighbourhood is read and each unselected vertex of it is decremented; one step for the test. -/
noncomputable def wStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : CovState V) (w : V) : CovState V × ℕ :=
  match decLoop (cn G w).toList { st with und := st.und.erase w } with
  | (st', a) => (st', a + 1)

theorem wStep_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st : CovState V) (w : V) (st' : CovState V) (a : ℕ)
    (h : wStep G st w = (st', a)) :
    st'.top = st.top ∧ st'.sel = st.sel ∧ st'.und = st.und.erase w ∧
      a ≤ 3 * (G.degree w + 1) ∧ covPhi st' ≤ covPhi st + (G.degree w + 1) := by
  unfold wStep at h
  rcases hd : decLoop (cn G w).toList { st with und := st.und.erase w } with ⟨s1, a1⟩
  simp only [hd, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨b1, b2, b3, b4, b5⟩ := decLoop_spec _ _ s1 a1 hd
  have hl : (cn G w).toList.length ≤ G.degree w + 1 := by
    rw [Finset.length_toList]
    exact cn_card_le G w
  have hphi : covPhi ({ st with und := st.und.erase w } : CovState V) = covPhi st := rfl
  refine ⟨b1, b2, b3, ?_, ?_⟩
  · omega
  · omega

/-- The vertices of `N[s]` that are still undominated. -/
noncomputable def newly {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (und : Finset V) : List V :=
  ((cn G s).filter (fun w => w ∈ und)).toList

/-- The loop over the newly dominated vertices. -/
noncomputable def wLoop {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → CovState V → CovState V × ℕ
  | [], st => (st, 0)
  | w :: ws, st =>
    match wStep G st w with
    | (st', a) =>
      match wLoop G ws st' with
      | (st'', b) => (st'', a + b)

theorem wLoop_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (ws : List V) (st st' : CovState V) (a : ℕ), wLoop G ws st = (st', a) → ws.Nodup →
      (∀ w ∈ ws, w ∈ st.und) →
      st'.top = st.top ∧ st'.sel = st.sel ∧
        a ≤ 3 * (ws.map (fun w => G.degree w + 1)).sum ∧
        covPhi st' ≤ covPhi st + (ws.map (fun w => G.degree w + 1)).sum ∧
        pf G st'.und + (ws.map (fun w => G.degree w + 1)).sum ≤ pf G st.und := by
  intro ws
  induction ws with
  | nil =>
    intro st st' a h _ _
    simp only [wLoop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, by simp, by simp, by simp⟩
  | cons w ws ih =>
    intro st st' a h hnd hsub
    simp only [wLoop] at h
    rcases h1 : wStep G st w with ⟨s1, a1⟩
    rcases h2 : wLoop G ws s1 with ⟨s2, a2⟩
    simp only [h1, h2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hw : w ∈ st.und := hsub w (by simp)
    obtain ⟨b1, b2, b3, b4, b5⟩ := wStep_spec G st w s1 a1 h1
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ ws, x ∈ s1.und := by
      intro x hx
      rw [b3]
      exact Finset.mem_erase.mpr ⟨fun hxw => hnd'.1 (hxw ▸ hx), hsub x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := ih s1 s2 a2 h2 hnd'.2 hsub'
    have hp := pf_erase G st.und w hw
    rw [b3] at c5
    simp only [List.map_cons, List.sum_cons]
    refine ⟨c1.trans b1, c2.trans b2, by omega, by omega, by omega⟩

/-- Selecting `s`: `N[s]` is read (`deg s + 1`), `s` is marked selected, and each newly dominated
vertex is processed. -/
noncomputable def selectVertex {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) (sp : CovState V) : CovState V × ℕ :=
  match wLoop G (newly G s sp.und) { sp with sel := insert s sp.sel } with
  | (st', a) => (st', a + (G.degree s + 1))

theorem selectVertex_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) (sp st' : CovState V) (a : ℕ)
    (h : selectVertex G s sp = (st', a)) :
    st'.top = sp.top ∧ st'.sel = insert s sp.sel ∧
      a + 4 * pf G st'.und + covPhi st' ≤ 4 * pf G sp.und + covPhi sp + (G.degree s + 1) := by
  unfold selectVertex at h
  rcases hw : wLoop G (newly G s sp.und) { sp with sel := insert s sp.sel } with ⟨s1, a1⟩
  simp only [hw, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hnd : (newly G s sp.und).Nodup := Finset.nodup_toList _
  have hsub : ∀ w ∈ newly G s sp.und,
      w ∈ ({ sp with sel := insert s sp.sel } : CovState V).und := by
    intro w hw'
    unfold newly at hw'
    rw [Finset.mem_toList, Finset.mem_filter] at hw'
    exact hw'.2
  obtain ⟨b1, b2, b3, b4, b5⟩ := wLoop_spec G _ _ s1 a1 hw hnd hsub
  have hphi : covPhi ({ sp with sel := insert s sp.sel } : CovState V) = covPhi sp := rfl
  have hpf : pf G ({ sp with sel := insert s sp.sel } : CovState V).und = pf G sp.und := rfl
  refine ⟨b1, b2, ?_⟩
  omega

/-- The loop of rounds, with fuel. -/
noncomputable def coverRun {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → CovState V → Finset V × ℕ
  | 0, st => (st.sel, 0)
  | f + 1, st =>
    if st.und = ∅ then (st.sel, 1)
    else
      match popNext (covPhi st + st.top + 1) st with
      | (none, sp, k) => (sp.sel, k + 1)
      | (some s, sp, k) =>
        match selectVertex G s sp with
        | (st', a) =>
          match coverRun G f st' with
          | (D, b) => (D, b + k + a + 1)

/-- Selecting an unselected vertex lowers `qf` by `deg s + 3`. -/
theorem qf_step {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (sel : Finset V) (s : V) (hs : s ∉ sel) :
    qf G (insert s sel) + (G.degree s + 3) ≤ qf G sel := by
  have h1 : insert s ((Finset.univ : Finset V).filter (fun v => v ∉ insert s sel)) ⊆
      (Finset.univ : Finset V).filter (fun v => v ∉ sel) := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hx with hx | hx
    · rw [hx]
      exact hs
    · exact fun h => (Finset.mem_filter.mp hx).2 (Finset.mem_insert_of_mem h)
  have h2 : s ∉ (Finset.univ : Finset V).filter (fun v => v ∉ insert s sel) := by
    intro h
    exact (Finset.mem_filter.mp h).2 (Finset.mem_insert_self _ _)
  have h3 := Finset.sum_le_sum_of_subset (f := fun v => G.degree v + 3) h1
  rw [Finset.sum_insert h2] at h3
  unfold qf
  omega

/-- The rounds take at most `covPhi + top + qf + 4 pf + 2` steps. -/
theorem coverRun_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (f : ℕ) (st : CovState V) (D : Finset V) (b : ℕ), coverRun G f st = (D, b) →
      b ≤ covPhi st + st.top + qf G st.sel + 4 * pf G st.und + 2 := by
  intro f
  induction f with
  | zero =>
    intro st D b h
    simp only [coverRun, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    omega
  | succ f ih =>
    intro st D b h
    simp only [coverRun] at h
    by_cases hu : st.und = ∅
    · rw [ite_eq_left hu] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      omega
    · rw [ite_eq_right hu] at h
      rcases hp : popNext (covPhi st + st.top + 1) st with ⟨o, sp, k⟩
      obtain ⟨a1, a2, a3, a4, a5⟩ := popNext_spec _ st o sp k hp
      rw [hp] at h
      cases o with
      | none =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        omega
      | some s =>
        rcases hs : selectVertex G s sp with ⟨st', a⟩
        rcases hr : coverRun G f st' with ⟨D', b'⟩
        simp only [hs, hr, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        have hsn : s ∉ sp.sel := by
          rw [a2]
          exact a4 s rfl
        obtain ⟨c1, c2, c3⟩ := selectVertex_spec G s sp st' a hs
        have ih' := ih st' D' b' hr
        have hq := qf_step G sp.sel s hsn
        rw [← c2, a2] at hq
        have hpu : pf G sp.und = pf G st.und := by rw [a3]
        rw [c1] at ih'
        omega

/-- The largest initial gain. -/
noncomputable def maxGain {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ : Finset V).sup (fun v => G.degree v + 1)

/-- The initial state: gain `deg v + 1`, each vertex in the bucket of its gain, nothing selected,
everything undominated. -/
noncomputable def covInit {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : CovState V where
  buckets := fun g => (Finset.univ : Finset V).toList.filter (fun v => decide (G.degree v + 1 = g))
  top := maxGain G
  gain := fun v => G.degree v + 1
  sel := ∅
  und := Finset.univ

theorem sum_fiber_le {V : Type*} (f : V → ℕ) (s : ℕ) :
    ∀ l : List V, ∑ g ∈ Finset.range s, (l.filter (fun v => decide (f v = g))).length ≤ l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    have h : ∀ g, ((a :: t).filter (fun v => decide (f v = g))).length =
        (t.filter (fun v => decide (f v = g))).length + (if f a = g then 1 else 0) := by
      intro g
      by_cases hg : f a = g
      · simp [hg]
      · simp [hg]
    simp only [h, Finset.sum_add_distrib, List.length_cons]
    have h2 : ∑ g ∈ Finset.range s, (if f a = g then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq]
      split_ifs <;> omega
    omega

theorem maxGain_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : maxGain G ≤ Fintype.card V := by
  unfold maxGain
  refine Finset.sup_le (fun v _ => ?_)
  have := G.degree_lt_card_verts v
  show G.degree v + 1 ≤ Fintype.card V
  omega

theorem covInit_phi_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : covPhi (covInit G) ≤ Fintype.card V := by
  have h := sum_fiber_le (fun v => G.degree v + 1) ((covInit G).top + 1)
    (Finset.univ : Finset V).toList
  rw [Finset.length_toList, Finset.card_univ] at h
  exact h

theorem covInit_qf_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    qf G (covInit G).sel ≤ 2 * G.edgeFinset.card + 3 * Fintype.card V := by
  have hf : (Finset.univ : Finset V).filter (fun v => v ∉ (covInit G).sel) = Finset.univ := by
    ext x
    simp [covInit]
  have hs : ∑ v : V, (G.degree v + 3) = (∑ v : V, (G.degree v + 1)) + ∑ v : V, 2 := by
    rw [← Finset.sum_add_distrib]
  unfold qf
  rw [hf, hs, sum_degree_succ, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

/-- `greedy_max_coverage_dominating_set`: the initial tables (`5 n + 1`), the rounds, and the
pruning. -/
noncomputable def maxCoverage {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V × ℕ :=
  match coverRun G (Fintype.card V + 1) (covInit G) with
  | (D, b) => ((prune G D).1, 5 * Fintype.card V + 1 + b + (prune G D).2)

/-- `max_coverage` takes at most `18 n + 18 m + 3` steps. -/
theorem maxCoverage_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (maxCoverage G).2 ≤ 18 * Fintype.card V + 18 * G.edgeFinset.card + 3 := by
  unfold maxCoverage
  rcases hr : coverRun G (Fintype.card V + 1) (covInit G) with ⟨D, b⟩
  simp only
  have h1 := coverRun_steps_le G _ _ D b hr
  have h2 := prune_steps_le G D
  have h3 := covInit_phi_le G
  have h4 := maxGain_le G
  have h5 := covInit_qf_le G
  have h6 : pf G (covInit G).und = 2 * G.edgeFinset.card + Fintype.card V := by
    unfold pf
    exact sum_degree_succ G
  have h7 : (covInit G).top = maxGain G := rfl
  omega

end Vega
