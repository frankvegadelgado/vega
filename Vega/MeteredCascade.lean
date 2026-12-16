module

public import Mathlib
public import Vega.MeteredReprune

@[expose] public section

/-!
# The pendant and isolated cascade as a metered program

`_run_cascade` of `furones/tscc_ds_reduction.py` keeps a queue of vertices of `H`-degree at most one
and a set `in_q` of the vertices that were ever queued. Popping `v`:

* if `v` is no longer in `H` nothing happens;
* if `v` has no neighbour, the neighbours of `v` in `G` are read and `v` is removed;
* if `v` has one neighbour `u` and the domination guard holds, the neighbours of `v` in `G` are read,
  `v` is removed and `u` is queued if its degree is now at most one;
* otherwise `u` is forced: the neighbours of `u` are listed, each neighbour `w` of `u` is scanned for
  a neighbour outside `N_H[u]` (the scan is limited by an allowance of `CASCADE_SCAN_FACTOR · (n + m)`
  reads per call), `u`, `v` and the neighbours without an outside neighbour are removed, and the kept
  neighbours of degree at most one are queued.

The program is written for every domination guard and every choice of the neighbours that are kept:
`Oracle` gives the guard and the choice of the kept neighbours from the whole state, so the bound holds
for the choices of the Python. The steps are the entries read: `deg v + 1` for the guard, `deg_H u`
for the list and again for the set, the reads of the scans (at most what is left of the allowance),
`deg_H x + 1` for each removed vertex and one for each kept neighbour.

The bound is by potential: the entries in the queue plus the vertices never queued, four times the sum
of `deg x + 1` over the vertices of `H`, and the allowance left.
-/

namespace Vega

open Finset

structure Cas (V : Type*) where
  alive : Finset V
  queue : List V
  inq : Finset V
  budget : ℕ

/-- The guard and the choice of the kept neighbours, from the whole state. -/
structure Oracle (V : Type*) where
  guarded : Cas V → V → Bool
  keep : Cas V → V → V → Bool

/-- The neighbours of `x` in `H`, the subgraph of `G` induced by `alive`. -/
noncomputable def hn {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alive : Finset V) (x : V) : Finset V :=
  (G.neighborFinset x).filter (fun y => y ∈ alive)

noncomputable def hd {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alive : Finset V) (x : V) : ℕ :=
  (hn G alive x).card

theorem hd_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (alive : Finset V) (x : V) : hd G alive x ≤ G.degree x := by
  unfold hd hn
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- The sum of `deg x + 1` over `alive`. -/
noncomputable def aSum {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alive : Finset V) : ℕ :=
  ∑ x ∈ alive, (G.degree x + 1)

/-- The entries in the queue plus the vertices never queued. -/
noncomputable def casPhi {V : Type*} [DecidableEq V] [Fintype V] (st : Cas V) : ℕ :=
  st.queue.length + (Finset.univ \ st.inq).card

/-- Queueing `cands`: the ones not queued before are appended. -/
noncomputable def enqNew {V : Type*} [DecidableEq V] (queue : List V) (inq cands : Finset V) :
    List V × Finset V :=
  (queue ++ (cands.filter (fun w => w ∉ inq)).toList, inq ∪ cands)

theorem enqNew_phi {V : Type*} [DecidableEq V] [Fintype V] (queue : List V)
    (inq cands : Finset V) :
    (enqNew queue inq cands).1.length + (Finset.univ \ (enqNew queue inq cands).2).card =
      queue.length + (Finset.univ \ inq).card := by
  unfold enqNew
  dsimp only
  have hE : cands.filter (fun w => w ∉ inq) ⊆ Finset.univ \ inq := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, hx.2⟩
  have hU : inq ∪ cands = inq ∪ cands.filter (fun w => w ∉ inq) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hS : (Finset.univ : Finset V) \ (inq ∪ cands) =
      (Finset.univ \ inq) \ cands.filter (fun w => w ∉ inq) := by
    rw [hU]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  have hc := Finset.card_sdiff_add_card_eq_card hE
  rw [List.length_append, Finset.length_toList, hS]
  omega

/-- The guard holds: the neighbours of `v` in `G` are read, `v` is removed, and `u` is queued when its
degree is at most one. -/
noncomputable def guardStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Cas V) (v u : V) (q : List V) : Cas V × ℕ :=
  ({ alive := st.alive.erase v,
     queue := (enqNew q st.inq
       (if u ∈ st.alive.erase v ∧ hd G (st.alive.erase v) u ≤ 1 then {u} else ∅)).1,
     inq := (enqNew q st.inq
       (if u ∈ st.alive.erase v ∧ hd G (st.alive.erase v) u ≤ 1 then {u} else ∅)).2,
     budget := st.budget }, G.degree v + 4)

theorem guardStep_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st st' : Cas V) (v u : V) (q : List V) (a : ℕ)
    (hv : v ∈ st.alive) (h : guardStep G st v u q = (st', a)) :
    a + casPhi st' + 4 * aSum G st'.alive + st'.budget ≤
      q.length + 1 + (Finset.univ \ st.inq).card + 4 * aSum G st.alive + st.budget := by
  unfold guardStep at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hp := enqNew_phi q st.inq
    (if u ∈ st.alive.erase v ∧ hd G (st.alive.erase v) u ≤ 1 then {u} else ∅)
  have hA : (G.degree v + 1) + ∑ x ∈ st.alive.erase v, (G.degree x + 1) = aSum G st.alive :=
    Finset.add_sum_erase st.alive (fun x => G.degree x + 1) hv
  unfold casPhi aSum at *
  dsimp only
  omega

/-- The neighbours of `u` other than `v`. -/
noncomputable def forceW {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Cas V) (u v : V) : Finset V :=
  (hn G st.alive u).erase v

/-- The neighbours that are kept. -/
noncomputable def forceK {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Oracle V) (st : Cas V) (u v : V) : Finset V :=
  (forceW G st u v).filter (fun w => o.keep st u w = true)

/-- The removed vertices: `u`, `v` and the neighbours that are not kept. -/
noncomputable def forceR {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Oracle V) (st : Cas V) (u v : V) : Finset V :=
  insert u (insert v ((forceW G st u v).filter (fun w => ¬ (o.keep st u w = true))))

/-- The reads of the scans: what the scans would read, limited by the allowance. -/
noncomputable def forceC {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Cas V) (u v : V) : ℕ :=
  min st.budget (∑ w ∈ forceW G st u v, hd G st.alive w)

/-- The kept neighbours that are queued: those that are left with degree at most one. -/
noncomputable def forceCands {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Oracle V) (st : Cas V) (u v : V) : Finset V :=
  (forceK G o st u v).filter (fun w => w ∈ st.alive \ forceR G o st u v ∧
    hd G (st.alive \ forceR G o st u v) w ≤ 1)

/-- `u` is forced. -/
noncomputable def forceStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Oracle V) (st : Cas V) (v u : V) (q : List V) : Cas V × ℕ :=
  ({ alive := st.alive \ forceR G o st u v,
     queue := (enqNew q st.inq (forceCands G o st u v)).1,
     inq := (enqNew q st.inq (forceCands G o st u v)).2,
     budget := st.budget - forceC G st u v },
   1 + (G.degree v + 1) + 2 * (hd G st.alive u + 1) + forceC G st u v +
     ∑ x ∈ forceR G o st u v, (hd G st.alive x + 1) + (forceK G o st u v).card)

theorem forceStep_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : Oracle V) (st st' : Cas V) (v u : V) (q : List V) (a : ℕ)
    (hv : v ∈ st.alive) (hu : u ∈ hn G st.alive v) (h : forceStep G o st v u q = (st', a)) :
    a + casPhi st' + 4 * aSum G st'.alive + st'.budget ≤
      q.length + 1 + (Finset.univ \ st.inq).card + 4 * aSum G st.alive + st.budget := by
  unfold forceStep at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hu' : G.Adj v u ∧ u ∈ st.alive := by
    unfold hn at hu
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
    exact hu
  have huv : u ≠ v := fun h => G.ne_of_adj hu'.1 h.symm
  have hWsub : forceW G st u v ⊆ st.alive := by
    intro x hx
    unfold forceW hn at hx
    rw [Finset.mem_erase, Finset.mem_filter] at hx
    exact hx.2.2
  have hRsub : forceR G o st u v ⊆ st.alive := by
    intro x hx
    unfold forceR at hx
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with hx | hx | hx
    · rw [hx]
      exact hu'.2
    · rw [hx]
      exact hv
    · exact hWsub hx.1
  have hvX : v ∉ (forceW G st u v).filter (fun w => ¬ (o.keep st u w = true)) := by
    intro h
    have h1 := (Finset.mem_filter.mp h).1
    unfold forceW at h1
    exact (Finset.mem_erase.mp h1).1 rfl
  have huX : u ∉ insert v ((forceW G st u v).filter (fun w => ¬ (o.keep st u w = true))) := by
    intro h
    rw [Finset.mem_insert] at h
    rcases h with h | h
    · exact huv h
    · have h1 := (Finset.mem_filter.mp h).1
      unfold forceW hn at h1
      rw [Finset.mem_erase, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at h1
      exact G.irrefl h1.2.1
  have hsd := Finset.sum_sdiff hRsub (f := fun x => G.degree x + 1)
  have hRdeg : (G.degree u + 1) + (G.degree v + 1) ≤ ∑ x ∈ forceR G o st u v, (G.degree x + 1) := by
    unfold forceR
    rw [Finset.sum_insert huX, Finset.sum_insert hvX]
    omega
  have hRhd : ∑ x ∈ forceR G o st u v, (hd G st.alive x + 1) ≤
      ∑ x ∈ forceR G o st u v, (G.degree x + 1) :=
    Finset.sum_le_sum (fun x _ => by
      have := hd_le G st.alive x
      omega)
  have hK : (forceK G o st u v).card ≤ hd G st.alive u := by
    calc (forceK G o st u v).card ≤ (forceW G st u v).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (hn G st.alive u).card := Finset.card_erase_le
      _ = hd G st.alive u := rfl
  have hdu := hd_le G st.alive u
  have hC : forceC G st u v ≤ st.budget := Nat.min_le_left _ _
  have hp := enqNew_phi q st.inq (forceCands G o st u v)
  unfold casPhi aSum at *
  dsimp only
  omega

/-- One pop. -/
noncomputable def cascStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Oracle V) (st : Cas V) (v : V) (q : List V) : Cas V × ℕ :=
  if v ∉ st.alive then ({ st with queue := q }, 1)
  else if hd G st.alive v = 0 then
    ({ st with queue := q, alive := st.alive.erase v }, G.degree v + 3)
  else if 2 ≤ hd G st.alive v then ({ st with queue := q }, 1)
  else if hne : (hn G st.alive v).Nonempty then
    (if o.guarded st v = true then guardStep G st v hne.choose q
     else forceStep G o st v hne.choose q)
  else ({ st with queue := q }, 1)

theorem cascStep_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : Oracle V) (st st' : Cas V) (v : V) (q : List V) (a : ℕ)
    (h : cascStep G o st v q = (st', a)) :
    a + casPhi st' + 4 * aSum G st'.alive + st'.budget ≤
      q.length + 1 + (Finset.univ \ st.inq).card + 4 * aSum G st.alive + st.budget := by
  unfold cascStep at h
  by_cases h1 : v ∉ st.alive
  · rw [ite_eq_left h1] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold casPhi
    dsimp only
    omega
  · rw [ite_eq_right h1] at h
    have hv : v ∈ st.alive := not_not.mp h1
    by_cases h2 : hd G st.alive v = 0
    · rw [ite_eq_left h2] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hA : (G.degree v + 1) + ∑ x ∈ st.alive.erase v, (G.degree x + 1) = aSum G st.alive :=
        Finset.add_sum_erase st.alive (fun x => G.degree x + 1) hv
      unfold casPhi aSum at *
      dsimp only
      omega
    · rw [ite_eq_right h2] at h
      by_cases h3 : 2 ≤ hd G st.alive v
      · rw [ite_eq_left h3] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        unfold casPhi
        dsimp only
        omega
      · rw [ite_eq_right h3] at h
        by_cases h4 : (hn G st.alive v).Nonempty
        · rw [dite_eq_left h4] at h
          by_cases h5 : o.guarded st v = true
          · rw [ite_eq_left h5] at h
            exact guardStep_spec G st st' v _ q a hv h
          · rw [ite_eq_right h5] at h
            exact forceStep_spec G o st st' v _ q a hv h4.choose_spec h
        · rw [dite_eq_right h4] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          unfold casPhi
          dsimp only
          omega

/-- The loop, with fuel. -/
noncomputable def cascRun {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Oracle V) : ℕ → Cas V → Cas V × ℕ
  | 0, st => (st, 0)
  | f + 1, st =>
    match st.queue, st with
    | [], _ => (st, 1)
    | v :: q, _ =>
      match cascStep G o st v q with
      | (st', a) =>
        match cascRun G o f st' with
        | (st'', b) => (st'', a + b)

/-- The loop takes at most `casPhi + 4 · aSum + budget + 1` steps. -/
theorem cascRun_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : Oracle V) :
    ∀ (f : ℕ) (st st' : Cas V) (b : ℕ), cascRun G o f st = (st', b) →
      b ≤ casPhi st + 4 * aSum G st.alive + st.budget + 1 := by
  intro f
  induction f with
  | zero =>
    intro st st' b h
    simp only [cascRun, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    omega
  | succ f ih =>
    intro st st' b h
    simp only [cascRun] at h
    rcases hq : st.queue with _ | ⟨v, q⟩
    · simp only [hq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      omega
    · simp only [hq] at h
      rcases hs : cascStep G o st v q with ⟨s1, a1⟩
      rcases hr : cascRun G o f s1 with ⟨s2, b2⟩
      simp only [hs, hr, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 := cascStep_spec G o st s1 v q a1 hs
      have h2 := ih s1 s2 b2 hr
      have h3 : casPhi st = q.length + 1 + (Finset.univ \ st.inq).card := by
        unfold casPhi
        rw [hq]
        simp only [List.length_cons]
      omega

/-- The cascade, from a state whose queue is a sublist of the queued set and whose allowance is at
most `8 (n + m)`, takes at most `13 n + 16 m + 1` steps. -/
theorem cascade_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : Oracle V) (f : ℕ) (st st' : Cas V) (b : ℕ)
    (hq : st.queue.length ≤ st.inq.card)
    (hb : st.budget ≤ 8 * (Fintype.card V + G.edgeFinset.card))
    (h : cascRun G o f st = (st', b)) :
    b ≤ 13 * Fintype.card V + 16 * G.edgeFinset.card + 1 := by
  have h1 := cascRun_steps_le G o f st st' b h
  have h2 : casPhi st ≤ Fintype.card V := by
    unfold casPhi
    rw [Finset.card_univ_sdiff]
    have := Finset.card_le_univ st.inq
    omega
  have h3 : aSum G st.alive ≤ 2 * G.edgeFinset.card + Fintype.card V := by
    unfold aSum
    have h' := Finset.sum_le_sum_of_subset (f := fun x => G.degree x + 1)
      (Finset.subset_univ st.alive)
    have h'' := sum_degree_succ G
    omega
  omega

end Vega
