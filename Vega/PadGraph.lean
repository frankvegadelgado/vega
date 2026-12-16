module

public import Mathlib
public import Vega.Hardness
public import Vega.Peeling
public import Vega.Treewidth

@[expose] public section

/-!
# The padded graph on `Fin n` and the reduction of Proposition `prop:hard`

For a graph `H` on `Fin m` and `n ≥ m + 2`, `padGraph m n H` is the graph on `Fin n` whose
vertices below `m` induce `H`, whose vertex `m` (the centre) is adjacent to all the vertices above
`m`, and in which no other pair is adjacent. The file proves

* `padGraph_padded`: it is a padded graph (`IsPadded`) with modulator `padX m n` and centre
  `padCentre`, and `padded_forestOutside`: its modulator is a feedback vertex set;
* `pad_dominating`: a dominating set `C` of `H` gives a dominating set of the padded graph with at
  most `|C| + 1` vertices;
* `restrict_dominating`: a dominating set `S` of the padded graph gives a dominating set of `H`
  with at most `|S| - 1` vertices (`restrictSet`).
-/

namespace Vega

/-- A graph in which every edge has an endpoint of degree one is acyclic. -/
theorem acyclic_of_leaf_edges {W : Type*} (G : SimpleGraph W)
    (h : ∀ a b, G.Adj a b → (∀ x, G.Adj a x → x = b) ∨ (∀ x, G.Adj b x → x = a)) :
    G.IsAcyclic := by
  refine SimpleGraph.isAcyclic_iff_forall_isBridge.2 ?_
  intro e
  refine Sym2.ind (fun a b => ?_) e
  intro hab
  have hab' : G.Adj a b := hab
  rw [SimpleGraph.isBridge_iff]
  try refine ⟨hab', ?_⟩
  rcases h a b hab' with h1 | h1
  · refine not_reachable_of_isolated (G \ SimpleGraph.fromEdgeSet {s(a, b)}) a b ?_
      (G.ne_of_adj hab').symm
    intro x hx
    obtain ⟨hax, hnot⟩ := (SimpleGraph.sdiff_adj _ _ _ _).1 hx
    apply hnot
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, G.ne_of_adj hax⟩
    rw [h1 x hax]
    exact Set.mem_singleton _
  · intro hr
    refine not_reachable_of_isolated (G \ SimpleGraph.fromEdgeSet {s(a, b)}) b a ?_
      (G.ne_of_adj hab') hr.symm
    intro x hx
    obtain ⟨hbx, hnot⟩ := (SimpleGraph.sdiff_adj _ _ _ _).1 hx
    apply hnot
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, G.ne_of_adj hbx⟩
    rw [h1 x hbx]
    exact Set.mem_singleton_iff.2 Sym2.eq_swap

/-- The modulator of a padded graph is a feedback vertex set: the rest is a star. -/
theorem padded_forestOutside {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (hp : IsPadded G X c) :
    ForestOutside G X := by
  unfold ForestOutside
  apply acyclic_of_leaf_edges
  intro a b hab
  have hab' : G.Adj a.1 b.1 := hab
  by_cases ha : a.1 = c
  · right
    intro x hx
    have hx' : G.Adj b.1 x.1 := hx
    have hbc : b.1 ≠ c := by
      intro hbc
      rw [ha, hbc] at hab'
      exact absurd rfl (G.ne_of_adj hab')
    have hxc : x.1 = c := by
      by_contra hxc
      exact hp.leaves b.1 x.1 b.2 x.2 hbc hxc hx'
    apply Subtype.ext
    rw [hxc, ha]
  · left
    intro x hx
    have hx' : G.Adj a.1 x.1 := hx
    have hbc : b.1 = c := by
      by_contra hbc
      exact hp.leaves a.1 b.1 a.2 b.2 ha hbc hab'
    have hxc : x.1 = c := by
      by_contra hxc
      exact hp.leaves a.1 x.1 a.2 x.2 ha hxc hx'
    apply Subtype.ext
    rw [hxc, hbc]

/-- The relation behind `padGraph`. -/
def padRel (m n : ℕ) (H : SimpleGraph (Fin m)) (a b : Fin n) : Prop :=
  (∃ (ha : a.1 < m) (hb : b.1 < m), H.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨ (a.1 = m ∧ m < b.1)

/-- The padded graph on `Fin n`: `H` on the vertices below `m`, and the centre `m` joined to every
vertex above it. -/
def padGraph (m n : ℕ) (H : SimpleGraph (Fin m)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (padRel m n H)

/-- The vertices of `H` in the padded graph. -/
def padX (m n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v.1 < m)

/-- A vertex of `Fin n` is in the modulator `padX m n` exactly when its index is below `m`. -/
theorem mem_padX {m n : ℕ} (v : Fin n) : v ∈ padX m n ↔ v.1 < m := by
  simp [padX]

/-- The centre of the star. -/
def padCentre (m n : ℕ) (h : m < n) : Fin n := ⟨m, h⟩

/-- The inclusion of `Fin m` in `Fin n`. -/
def padIncl {m n : ℕ} (h : m ≤ n) (i : Fin m) : Fin n := ⟨i.1, lt_of_lt_of_le i.2 h⟩

/-- The inclusion `padIncl` of `Fin m` in `Fin n` is injective. -/
theorem padIncl_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (padIncl h) := by
  intro a b hab
  exact Fin.ext (Fin.mk.inj hab)

/-- Two vertices below `m` are adjacent in the padded graph exactly when they are adjacent in `H`. -/
theorem padGraph_adj_inner {m n : ℕ} (H : SimpleGraph (Fin m)) (a b : Fin n)
    (ha : a.1 < m) (hb : b.1 < m) :
    (padGraph m n H).Adj a b ↔ H.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  unfold padGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨_, _, hH⟩ | ⟨h1, _⟩
      · exact hH
      · omega
    · rcases h with ⟨_, _, hH⟩ | ⟨h1, _⟩
      · exact hH.symm
      · omega
  · intro hH
    refine ⟨?_, Or.inl (Or.inl ⟨ha, hb, hH⟩)⟩
    intro hab
    exact H.ne_of_adj hH (by subst hab; rfl)

/-- No edge of the padded graph joins a vertex below `m` to a vertex from `m` on: no edge leaves the modulator. -/
theorem padGraph_not_adj_mixed {m n : ℕ} (H : SimpleGraph (Fin m)) (a b : Fin n)
    (ha : a.1 < m) (hb : m ≤ b.1) : ¬ (padGraph m n H).Adj a b := by
  unfold padGraph
  rw [SimpleGraph.fromRel_adj]
  rintro ⟨_, h | h⟩
  · rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> omega
  · rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> omega

/-- Two vertices from `m` on are adjacent in the padded graph exactly when they are distinct and one of them is the centre `m`: they form a star. -/
theorem padGraph_adj_outer {m n : ℕ} (H : SimpleGraph (Fin m)) (a b : Fin n)
    (ha : m ≤ a.1) (hb : m ≤ b.1) :
    (padGraph m n H).Adj a b ↔ a ≠ b ∧ (a.1 = m ∨ b.1 = m) := by
  unfold padGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · rcases h with ⟨h1, _, _⟩ | ⟨h1, _⟩
      · omega
      · exact ⟨hne, Or.inl h1⟩
    · rcases h with ⟨h1, _, _⟩ | ⟨h1, _⟩
      · omega
      · exact ⟨hne, Or.inr h1⟩
  · rintro ⟨hne, h⟩
    have hv : a.1 ≠ b.1 := fun e => hne (Fin.ext e)
    rcases h with h | h
    · exact ⟨hne, Or.inl (Or.inr ⟨h, by omega⟩)⟩
    · exact ⟨hne, Or.inr (Or.inr ⟨h, by omega⟩)⟩

/-- The centre of the padded graph is adjacent to every vertex above it. -/
theorem padGraph_adj_centre {m n : ℕ} (H : SimpleGraph (Fin m)) (h : m < n) (b : Fin n)
    (hb : m < b.1) : (padGraph m n H).Adj (padCentre m n h) b := by
  refine (padGraph_adj_outer H (padCentre m n h) b (le_refl m) (le_of_lt hb)).2 ⟨?_, Or.inl rfl⟩
  intro e
  have e' := congrArg Fin.val e
  have h0 : (padCentre m n h).1 = m := rfl
  omega

/-- The padded graph is a padded graph in the sense of `IsPadded`. -/
theorem padGraph_padded {m n : ℕ} (H : SimpleGraph (Fin m)) (h : m < n) :
    IsPadded (padGraph m n H) (padX m n) (padCentre m n h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc
    rw [mem_padX] at hc
    have h0 : (padCentre m n h).1 = m := rfl
    omega
  · intro v hv
    rw [mem_padX] at hv
    have hm : m ≤ v.1 := not_lt.1 hv
    rcases Nat.eq_or_lt_of_le hm with h1 | h1
    · left
      exact Fin.ext h1.symm
    · right
      exact padGraph_adj_centre H h v h1
  · intro x hx v hv
    rw [mem_padX] at hx hv
    exact padGraph_not_adj_mixed H x v hx (not_lt.1 hv)
  · intro u v hu hv huc hvc
    rw [mem_padX] at hu hv
    rw [padGraph_adj_outer H u v (not_lt.1 hu) (not_lt.1 hv)]
    rintro ⟨_, h1 | h1⟩
    · exact huc (Fin.ext h1)
    · exact hvc (Fin.ext h1)

/-- The modulator `padX m n` has exactly `m` vertices when `m ≤ n`. -/
theorem card_padX {m n : ℕ} (h : m ≤ n) : (padX m n).card = m := by
  have : padX m n = (Finset.univ : Finset (Fin m)).image (padIncl h) := by
    ext v
    rw [mem_padX, Finset.mem_image]
    constructor
    · intro hv
      exact ⟨⟨v.1, hv⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · rintro ⟨i, _, rfl⟩
      exact i.2
  rw [this, Finset.card_image_of_injective _ (padIncl_injective h)]
  simp

/-- A dominating set of `H` gives a dominating set of the padded graph with one more vertex. -/
theorem pad_dominating {m n : ℕ} (H : SimpleGraph (Fin m)) (hmn : m + 2 ≤ n)
    (C : Finset (Fin m)) (hC : IsDominating H C) :
    IsDominating (padGraph m n H)
      (insert (padCentre m n (by omega)) (C.image (padIncl (by omega : m ≤ n)))) ∧
    (insert (padCentre m n (by omega)) (C.image (padIncl (by omega : m ≤ n)))).card ≤
      C.card + 1 := by
  refine ⟨?_, ?_⟩
  · intro v
    by_cases hv : v.1 < m
    · rcases hC ⟨v.1, hv⟩ with h | ⟨u, hu, hadj⟩
      · left
        exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨v.1, hv⟩, h, Fin.ext rfl⟩)
      · right
        refine ⟨padIncl (by omega : m ≤ n) u, Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨u, hu, rfl⟩), ?_⟩
        exact (padGraph_adj_inner H (padIncl (by omega : m ≤ n) u) v u.2 hv).2 hadj
    · have hm : m ≤ v.1 := not_lt.1 hv
      rcases Nat.eq_or_lt_of_le hm with h1 | h1
      · left
        exact Finset.mem_insert.2 (Or.inl (Fin.ext h1.symm))
      · right
        exact ⟨padCentre m n (by omega), Finset.mem_insert_self _ _,
          padGraph_adj_centre H (by omega) v h1⟩
  · exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_image_le 1)

/-- The vertices of `H` that belong to a set of the padded graph. -/
def restrictSet {m n : ℕ} (h : m ≤ n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => padIncl h i ∈ S)

/-- A dominating set of the padded graph gives a dominating set of `H` with at least one vertex
fewer. -/
theorem restrict_dominating {m n : ℕ} (H : SimpleGraph (Fin m)) (hmn : m + 2 ≤ n)
    (S : Finset (Fin n)) (hS : IsDominating (padGraph m n H) S) :
    IsDominating H (restrictSet (by omega : m ≤ n) S) ∧
      (restrictSet (by omega : m ≤ n) S).card + 1 ≤ S.card := by
  have hmn' : m ≤ n := by omega
  refine ⟨?_, ?_⟩
  · intro i
    rcases hS (padIncl hmn' i) with h | ⟨u, hu, hadj⟩
    · left
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    · have hu1 : u.1 < m := by
        by_contra hcon
        exact padGraph_not_adj_mixed H (padIncl hmn' i) u i.2 (not_lt.1 hcon) hadj.symm
      right
      refine ⟨⟨u.1, hu1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hj : padIncl hmn' ⟨u.1, hu1⟩ = u := Fin.ext rfl
        rw [hj]
        exact hu
      · exact (padGraph_adj_inner H u (padIncl hmn' i) hu1 i.2).1 hadj
  · have hc : ∃ w ∈ S, m ≤ w.1 := by
      rcases hS (padCentre m n (by omega)) with h | ⟨u, hu, hadj⟩
      · exact ⟨_, h, le_refl m⟩
      · refine ⟨u, hu, ?_⟩
        by_contra hcon
        exact padGraph_not_adj_mixed H u (padCentre m n (by omega)) (not_le.1 hcon)
          (le_refl m) hadj
    obtain ⟨w, hwS, hw⟩ := hc
    have hsub : insert w ((restrictSet hmn' S).image (padIncl hmn')) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]
        exact hwS
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hi).2
    have hnot : w ∉ (restrictSet hmn' S).image (padIncl hmn') := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
      have h1 : (padIncl hmn' i).1 = w.1 := by rw [hi]
      have h2 : i.1 = w.1 := h1
      have h3 := i.2
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (padIncl_injective hmn')] at this
    exact this

end Vega
