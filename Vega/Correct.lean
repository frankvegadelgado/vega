module

public import Mathlib
public import Vega.MeteredSweeps

@[expose] public section

/-!
# The strategies return dominating sets

`Vega.Metered` and `Vega.MeteredSweeps` prove the steps of the strategies as programs. This module
proves that their output dominates the graph, for `reverseDelete` (the four modes),
`closedDegree`, `lowDegreeWitness` and `mediumDegreeWitness`.

* `prune`, and `reverseDelete`, which starts from all the vertices, run the loop of `delStep`; the
  loop keeps a table that is the number of selected vertices in each closed neighbourhood
  (`cntOf`), and deletes a vertex only when every vertex of its closed neighbourhood has count at
  least two. The invariant `DelInv` (the table is `cntOf`, and every count is at least one) is kept
  by `delStep` (`delStep_inv`), and a set whose counts are at least one dominates the graph
  (`isDominating_of_cnt`): `prune_dominating`, `reverseDelete_dominating`.
* The sweep of `cdStep` keeps a chosen set and a dominated set. The invariant `CdInv` (every
  dominated vertex is chosen or adjacent to a chosen vertex) is kept (`cdStep_inv`), and every
  vertex of the list is in the dominated set at the end (`runLoop_cover`), so a sweep over all the
  vertices returns a dominating set (`cdLoop_dominating`); then `closedDegree_dominating`,
  `scoreSweep_dominating`, `lowDegreeWitness_dominating`.
* `mediumDegreeWitness` returns the empty set when no vertex has degree at most `avgThreshold`;
  a graph with a vertex has one (`exists_low_degree`), so `mediumDegreeWitness_dominating`.

`maxCoverage` is in `Vega.CorrectMaxCoverage`.
-/

namespace Vega

open Finset

/-- A property of the state kept by every iteration of a loop holds at the end. -/
theorem runLoop_inv {α V : Type*} (f : α → V → α × ℕ) (P : α → Prop)
    (hf : ∀ a v, P a → P (f a v).1) (init : α) (h0 : P init) (l : List V) :
    P (runLoop f init l).1 := by
  unfold runLoop
  have key : ∀ (l : List V) (p : α × ℕ), P p.1 →
      P (l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) p).1 := by
    intro l
    induction l with
    | nil => intro p hp; exact hp
    | cons v l ih =>
      intro p hp
      rw [List.foldl_cons]
      exact ih _ (hf p.1 v hp)
  exact key l (init, 0) h0

theorem runLoop_mono {α V : Type*} (f : α → V → α × ℕ) (Cov : α → V → Prop)
    (hmono : ∀ a v x, Cov a x → Cov (f a v).1 x) :
    ∀ (l : List V) (p : α × ℕ) (x : V), Cov p.1 x →
      Cov (l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) p).1 x := by
  intro l
  induction l with
  | nil => intro p x h; exact h
  | cons v l ih =>
    intro p x h
    rw [List.foldl_cons]
    exact ih _ x (hmono p.1 v x h)

/-- If an iteration never forgets and always records its vertex, every vertex of the list is
recorded at the end. -/
theorem runLoop_cover {α V : Type*} (f : α → V → α × ℕ) (Cov : α → V → Prop)
    (hmono : ∀ a v x, Cov a x → Cov (f a v).1 x) (hnew : ∀ a v, Cov (f a v).1 v)
    (init : α) (l : List V) : ∀ x ∈ l, Cov (runLoop f init l).1 x := by
  unfold runLoop
  have key : ∀ (l : List V) (p : α × ℕ), ∀ x ∈ l,
      Cov (l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) p).1 x := by
    intro l
    induction l with
    | nil => intro p x hx; simp at hx
    | cons v l ih =>
      intro p x hx
      rw [List.foldl_cons]
      rcases List.mem_cons.1 hx with h | h
      · rw [h]
        exact runLoop_mono f Cov hmono l _ v (hnew p.1 v)
      · exact ih _ x h
  exact key l (init, 0)

theorem mem_cn {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v u : V) : u ∈ cn G v ↔ u = v ∨ G.Adj v u := by
  unfold cn
  rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]

theorem mem_cn_comm {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : u ∈ cn G v ↔ v ∈ cn G u := by
  rw [mem_cn, mem_cn]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

theorem one_le_cntOf_iff {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (u : V) :
    1 ≤ cntOf G S u ↔ ∃ x ∈ S, x ∈ cn G u := by
  unfold cntOf
  show 0 < _ ↔ _
  rw [Finset.card_pos]
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_filter] at hx
    exact ⟨x, hx.2, hx.1⟩
  · rintro ⟨x, hx, hxc⟩
    exact ⟨x, Finset.mem_filter.2 ⟨hxc, hx⟩⟩

/-- A set whose every closed neighbourhood meets it dominates the graph. -/
theorem isDominating_of_cnt {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (h : ∀ u, 1 ≤ cntOf G S u) : IsDominating G S := by
  intro u
  obtain ⟨x, hx, hxc⟩ := (one_le_cntOf_iff G S u).1 (h u)
  rcases (mem_cn G u x).1 hxc with h1 | h1
  · left
    rw [← h1]
    exact hx
  · right
    exact ⟨x, hx, h1.symm⟩

theorem cnt_of_isDominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (h : IsDominating G S) (u : V) : 1 ≤ cntOf G S u := by
  rw [one_le_cntOf_iff]
  rcases h u with h1 | ⟨y, hy, hadj⟩
  · exact ⟨u, h1, (mem_cn G u u).2 (Or.inl rfl)⟩
  · exact ⟨y, hy, (mem_cn G u y).2 (Or.inr hadj.symm)⟩

theorem cntOf_erase {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v u : V) (hv : v ∈ S) :
    cntOf G (S.erase v) u = if u ∈ cn G v then cntOf G S u - 1 else cntOf G S u := by
  unfold cntOf
  by_cases hu : u ∈ cn G v
  · rw [ite_eq_left hu]
    have hvu : v ∈ cn G u := (mem_cn_comm G u v).1 hu
    have h2 : (cn G u).filter (fun x => x ∈ S.erase v) =
        ((cn G u).filter (fun x => x ∈ S)).erase v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [h2, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hvu, hv⟩)]
  · rw [ite_eq_right hu]
    have hvu : v ∉ cn G u := fun h => hu ((mem_cn_comm G u v).2 h)
    congr 1
    apply Finset.filter_congr
    intro x hx
    rw [Finset.mem_erase]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun hxv => hvu (by rw [← hxv]; exact hx), h⟩

theorem cntOf_univ {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : cntOf G Finset.univ u = G.degree u + 1 := by
  unfold cntOf
  have h1 : (cn G u).filter (fun x => x ∈ (Finset.univ : Finset V)) = cn G u :=
    Finset.filter_true_of_mem (fun x _ => Finset.mem_univ x)
  rw [h1]
  have hn : u ∉ G.neighborFinset u := by
    rw [SimpleGraph.mem_neighborFinset]
    exact G.irrefl
  unfold cn
  rw [Finset.card_insert_eq_ite, ite_eq_right hn, SimpleGraph.card_neighborFinset_eq_degree]

/-- The invariant of the deletion loop: the table is the number of selected vertices in each
closed neighbourhood, and each count is at least one. -/
def DelInv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Finset V × (V → ℕ)) : Prop :=
  (∀ u, st.2 u = cntOf G st.1 u) ∧ ∀ u, 1 ≤ st.2 u

theorem delStep_inv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Finset V × (V → ℕ)) (v : V) (h : DelInv G a) :
    DelInv G (delStep G a v).1 := by
  unfold delStep
  by_cases hv : v ∈ a.1
  · by_cases hall : ∀ u ∈ cn G v, 2 ≤ a.2 u
    · rw [ite_eq_left hv, ite_eq_left hall]
      refine ⟨fun u => ?_, fun u => ?_⟩
      · show (if u ∈ cn G v then a.2 u - 1 else a.2 u) = cntOf G (a.1.erase v) u
        rw [cntOf_erase G a.1 v u hv, h.1 u]
      · show 1 ≤ (if u ∈ cn G v then a.2 u - 1 else a.2 u)
        by_cases hu : u ∈ cn G v
        · rw [ite_eq_left hu]
          have h2 := hall u hu
          omega
        · rw [ite_eq_right hu]
          exact h.2 u
    · rw [ite_eq_left hv, ite_eq_right hall]
      exact h
  · rw [ite_eq_right hv]
    exact h

/-- Deleting redundant vertices keeps a dominating set dominating. -/
theorem prune_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (hD : IsDominating G D) :
    IsDominating G (prune G D).1 := by
  have h0 : DelInv G (D, cntOf G D) := ⟨fun u => rfl, cnt_of_isDominating G D hD⟩
  have h1 := runLoop_inv (delStep G) (DelInv G) (fun a v h => delStep_inv G a v h)
    (D, cntOf G D) h0 D.toList
  show IsDominating G (runLoop (delStep G) (D, cntOf G D) D.toList).1.1
  refine isDominating_of_cnt G _ (fun u => ?_)
  have h2 := h1.1 u
  have h3 := h1.2 u
  omega

/-- Every mode of `reverse_delete_dominating_set` returns a dominating set. -/
theorem reverseDelete_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (mode : RDMode) : IsDominating G (reverseDelete G mode).1 := by
  have h0 : DelInv G ((Finset.univ : Finset V), (fun u => G.degree u + 1)) :=
    ⟨fun u => (cntOf_univ G u).symm, fun u => Nat.le_add_left 1 _⟩
  have h1 := runLoop_inv (delStep G) (DelInv G) (fun a v h => delStep_inv G a v h)
    ((Finset.univ : Finset V), (fun u => G.degree u + 1)) h0 (rdOrder G mode)
  show IsDominating G (runLoop (delStep G) ((Finset.univ : Finset V), (fun u => G.degree u + 1))
    (rdOrder G mode)).1.1
  refine isDominating_of_cnt G _ (fun u => ?_)
  have h2 := h1.1 u
  have h3 := h1.2 u
  omega

/-- The invariant of the sweep: every dominated vertex is chosen or adjacent to a chosen one. -/
def CdInv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Finset V × Finset V) : Prop :=
  ∀ u ∈ st.2, u ∈ st.1 ∨ ∃ x ∈ st.1, G.Adj x u

theorem cdStep_inv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Finset V × Finset V) (v : V) (h : CdInv G a) :
    CdInv G (cdStep G a v).1 := by
  unfold cdStep
  by_cases h1 : a.2.card = Fintype.card V
  · rw [ite_eq_left h1]
    exact h
  · rw [ite_eq_right h1]
    by_cases h2 : ∀ u ∈ cn G v, u ∈ a.2
    · rw [ite_eq_left h2]
      exact h
    · rw [ite_eq_right h2]
      intro u hu
      show u ∈ insert v a.1 ∨ ∃ x ∈ insert v a.1, G.Adj x u
      have hu' : u ∈ a.2 ∪ cn G v := hu
      rcases Finset.mem_union.1 hu' with hu1 | hu1
      · rcases h u hu1 with h3 | ⟨x, hx, hax⟩
        · exact Or.inl (Finset.mem_insert_of_mem h3)
        · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, hax⟩
      · rcases (mem_cn G v u).1 hu1 with h3 | h3
        · left
          rw [h3]
          exact Finset.mem_insert_self v a.1
        · exact Or.inr ⟨v, Finset.mem_insert_self v a.1, h3⟩

theorem cdStep_mono {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Finset V × Finset V) (v x : V) (hx : x ∈ a.2) :
    x ∈ (cdStep G a v).1.2 := by
  unfold cdStep
  by_cases h1 : a.2.card = Fintype.card V
  · rw [ite_eq_left h1]
    exact hx
  · rw [ite_eq_right h1]
    by_cases h2 : ∀ u ∈ cn G v, u ∈ a.2
    · rw [ite_eq_left h2]
      exact hx
    · rw [ite_eq_right h2]
      exact Finset.mem_union_left _ hx

theorem cdStep_new {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Finset V × Finset V) (v : V) : v ∈ (cdStep G a v).1.2 := by
  unfold cdStep
  by_cases h1 : a.2.card = Fintype.card V
  · rw [ite_eq_left h1]
    show v ∈ a.2
    rw [Finset.eq_univ_of_card a.2 h1]
    exact Finset.mem_univ v
  · rw [ite_eq_right h1]
    by_cases h2 : ∀ u ∈ cn G v, u ∈ a.2
    · rw [ite_eq_left h2]
      exact h2 v ((mem_cn G v v).2 (Or.inl rfl))
    · rw [ite_eq_right h2]
      exact Finset.mem_union_right _ ((mem_cn G v v).2 (Or.inl rfl))

/-- A sweep over a list that contains every vertex returns a dominating set. -/
theorem cdLoop_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (hl : ∀ v, v ∈ l) :
    IsDominating G (runLoop (cdStep G) ((∅ : Finset V), (∅ : Finset V)) l).1.1 := by
  have h1 := runLoop_inv (cdStep G) (CdInv G) (fun a v h => cdStep_inv G a v h)
    ((∅ : Finset V), (∅ : Finset V)) (fun u hu => by simp at hu) l
  have h2 := runLoop_cover (cdStep G) (fun (a : Finset V × Finset V) x => x ∈ a.2)
    (fun a v x hx => cdStep_mono G a v x hx) (fun a v => cdStep_new G a v)
    ((∅ : Finset V), (∅ : Finset V)) l
  intro u
  exact h1 u (h2 u (hl u))

theorem mem_of_perm_univ {V : Type*} [DecidableEq V] [Fintype V] (l : List V)
    (h : l.Perm (Finset.univ : Finset V).toList) : ∀ v, v ∈ l := fun v =>
  h.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ v))

/-- `greedy_closed_degree_dominating_set` returns a dominating set. -/
theorem closedDegree_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsDominating G (closedDegree G).1 := by
  unfold closedDegree
  exact prune_dominating G _
    (cdLoop_dominating G (cdOrder G) (mem_of_perm_univ _ (cdOrder_perm G)))

/-- The score sweeps return dominating sets, for every score. -/
theorem scoreSweep_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (score : V → ℕ) (setup : ℕ) :
    IsDominating G (scoreSweep G score setup).1 := by
  unfold scoreSweep
  exact prune_dominating G _
    (cdLoop_dominating G (sweepOrder score) (mem_of_perm_univ _ (sweepOrder_perm score)))

theorem lowDegreeWitness_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsDominating G (lowDegreeWitness G).1 := by
  unfold lowDegreeWitness
  exact scoreSweep_dominating G _ _

/-- A graph with a vertex has a vertex of degree at most `avgThreshold`. -/
theorem exists_low_degree {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : Nonempty V) : ∃ w, G.degree w ≤ avgThreshold G := by
  by_contra hcon
  push_neg at hcon
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.2 hV
  have hall : ∀ w : V, avgThreshold G + 1 ≤ G.degree w := fun w => hcon w
  have hsum : Fintype.card V * (avgThreshold G + 1) ≤ 2 * G.edgeFinset.card := by
    calc Fintype.card V * (avgThreshold G + 1) = ∑ w : V, (avgThreshold G + 1) := by simp
      _ ≤ ∑ w : V, G.degree w := Finset.sum_le_sum (fun w _ => hall w)
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have h1 : (2 * G.edgeFinset.card) / max 1 (Fintype.card V) ≤ avgThreshold G := by
    unfold avgThreshold
    exact le_max_right _ _
  have h2 : max 1 (Fintype.card V) = Fintype.card V := max_eq_right hn
  rw [h2] at h1
  have h3 := Nat.lt_mul_div_succ (2 * G.edgeFinset.card) hn
  have h4 : Fintype.card V * ((2 * G.edgeFinset.card) / Fintype.card V + 1) ≤
      Fintype.card V * (avgThreshold G + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ h1)
  exact lt_irrefl _ (lt_of_lt_of_le h3 (le_trans h4 hsum))

theorem mediumDegreeWitness_dominating {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : IsDominating G (mediumDegreeWitness G).1 := by
  unfold mediumDegreeWitness
  split_ifs with h
  · exact scoreSweep_dominating G _ _
  · by_cases hV : Nonempty V
    · exfalso
      apply h
      obtain ⟨w, hw⟩ := exists_low_degree G hV
      exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩⟩
    · intro v
      exact absurd ⟨v⟩ hV

end Vega
