module

public import Mathlib
public import Vega.Basic
public import Vega.Portfolio

@[expose] public section

/-!
# The feedback vertex set peeling

The residual multigraph of the peeling is represented by a simple graph `S`: a parallel edge is an
extra vertex of degree two, so that a cycle of the multigraph is a cycle of `S`. `delSet S Z` is
`S` without the vertices of `Z`. `PeelOK Z S` says that `S` is reduced to the empty graph by

* `leaf`: a vertex with at most one neighbour is removed;
* `suppress`: a vertex `v` whose neighbours are `y ≠ z`, not adjacent, is removed and the edge
  `y z` is added;
* `fresh`: the same when `y` and `z` are adjacent, the new connection being a path through a new
  vertex `t` (a parallel edge);
* `cut`: a vertex of `Z` is removed.

`peel_acyclic` proves that `S` minus `Z` is then acyclic, and `forestOutside_of_peel` that
`G - X` is a forest when `Z` is `X`.
-/

namespace Vega

/-- `S` without the vertices of `Z`. -/
def delSet {U : Type*} (S : SimpleGraph U) (Z : Set U) : SimpleGraph U :=
  SimpleGraph.fromRel (fun a b => S.Adj a b ∧ a ∉ Z ∧ b ∉ Z)

/-- Adjacency in `delSet S Z`: adjacent in `S`, with both endpoints outside `Z`. -/
theorem delSet_adj {U : Type*} (S : SimpleGraph U) (Z : Set U) (a b : U) :
    (delSet S Z).Adj a b ↔ S.Adj a b ∧ a ∉ Z ∧ b ∉ Z := by
  unfold delSet
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
  · intro h
    exact ⟨S.ne_of_adj h.1, Or.inl h⟩

/-- A subgraph of an acyclic graph is acyclic. -/
theorem acyclic_of_le {U : Type*} {A B : SimpleGraph U} (h : A ≤ B) (hB : B.IsAcyclic) :
    A.IsAcyclic := by
  let f : A →g B := { toFun := id, map_rel' := fun {a b} hab => h hab }
  exact SimpleGraph.IsAcyclic.comap f (fun a b hab => hab) hB

/-- Deleting a vertex of `Z` before deleting `Z` changes nothing. -/
theorem delSet_delSet {U : Type*} (S : SimpleGraph U) (Z : Set U) (b : U) (hb : b ∈ Z) :
    delSet (delSet S {b}) Z = delSet S Z := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  simp only [delSet_adj]
  constructor
  · rintro ⟨⟨h, _, _⟩, hz⟩
    exact ⟨h, hz⟩
  · rintro ⟨h, hx, hy⟩
    refine ⟨⟨h, ?_, ?_⟩, hx, hy⟩
    · intro e
      rw [Set.mem_singleton_iff] at e
      exact hx (e ▸ hb)
    · intro e
      rw [Set.mem_singleton_iff] at e
      exact hy (e ▸ hb)

/-- `delSet` is monotone in the graph. -/
theorem delSet_mono {U : Type*} {S S' : SimpleGraph U} (h : S ≤ S') (Z : Set U) :
    delSet S Z ≤ delSet S' Z := by
  intro a b hab
  rw [delSet_adj] at hab ⊢
  exact ⟨h hab.1, hab.2⟩

/-- A vertex with no neighbour reaches no other vertex. -/
theorem not_reachable_of_isolated {U : Type*} (T : SimpleGraph U) (v a : U)
    (hiso : ∀ x, ¬ T.Adj v x) (hav : a ≠ v) : ¬ T.Reachable v a := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hav rfl
  | cons h _ => exact hiso _ h

/-- Adding a pendant edge to an acyclic graph at an isolated vertex keeps it acyclic. -/
theorem acyclic_pendant {U : Type*} (T : SimpleGraph U) (hT : T.IsAcyclic) (v a : U)
    (hiso : ∀ x, ¬ T.Adj v x) : (T ⊔ SimpleGraph.edge v a).IsAcyclic := by
  by_cases hav : a = v
  · subst hav
    refine acyclic_of_le ?_ hT
    intro x y hxy
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hxy
    rcases hxy with h | ⟨hh, hne⟩
    · exact h
    · exfalso
      rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.trans h2.symm)
      · exact hne (h1.trans h2.symm)
  · exact SimpleGraph.IsAcyclic.sup_edge_of_not_reachable
      (not_reachable_of_isolated T v a hiso hav) hT

/-- Suppressing a vertex of degree two whose neighbours are not adjacent. -/
theorem acyclic_of_suppress {U : Type*} (R : SimpleGraph U) (v y z : U)
    (hvy : R.Adj v y) (hvz : R.Adj v z) (hyz : y ≠ z)
    (hn : ∀ a, R.Adj v a → a = y ∨ a = z) (hnadj : ¬ R.Adj y z)
    (h : (delSet R {v} ⊔ SimpleGraph.edge y z).IsAcyclic) : R.IsAcyclic := by
  set T := delSet R {v} ⊔ SimpleGraph.edge y z with hTdef
  have hvyne : v ≠ y := R.ne_of_adj hvy
  have hvzne : v ≠ z := R.ne_of_adj hvz
  have hTyz : T.Adj y z := by
    rw [hTdef, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hyz⟩
  set T₀ := T \ SimpleGraph.fromEdgeSet {s(y, z)} with hT₀def
  have hT₀ : T₀.IsAcyclic := acyclic_of_le (fun a b hab => ((SimpleGraph.sdiff_adj _ _ _ _).1 hab).1) h
  have hbr : ¬ T₀.Reachable y z := by
    have hmem : s(y, z) ∈ T.edgeSet := by
      rw [SimpleGraph.mem_edgeSet]
      exact hTyz
    have hb := (SimpleGraph.isAcyclic_iff_forall_isBridge.1 h) hmem
    exact hb
  have hviso : ∀ x, ¬ T₀.Adj v x := by
    intro x hx
    have hx' : T.Adj v x := ((SimpleGraph.sdiff_adj _ _ _ _).1 hx).1
    rw [hTdef, SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hx'
    rcases hx' with hx' | ⟨hh, _⟩
    · rw [delSet_adj] at hx'
      exact hx'.2.1 rfl
    · rcases hh with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hvyne h1
      · exact hvzne h1
  have hvT₀ : ∀ x, ¬ T₀.Adj x v := fun x hx => hviso x hx.symm
  have hy : ¬ T₀.Reachable y v := by
    intro hr
    exact not_reachable_of_isolated T₀ v y hviso hvyne.symm hr.symm
  have hT₁ : (T₀ ⊔ SimpleGraph.edge y v).IsAcyclic :=
    SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hy hT₀
  have hnr : ¬ (T₀ ⊔ SimpleGraph.edge y v).Reachable v z := by
    intro hr
    classical
    let φ : U → U := fun x => if x = v then y else x
    have hlift : Relation.ReflTransGen T₀.Adj (φ v) (φ z) := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      refine hr.lift' φ ?_
      intro a b hab
      show Relation.ReflTransGen T₀.Adj (φ a) (φ b)
      rw [SimpleGraph.sup_adj] at hab
      rcases hab with hab | hab
      · have ha : a ≠ v := fun e => hviso b (e ▸ hab)
        have hb : b ≠ v := fun e => hvT₀ a (e ▸ hab)
        have e1 : φ a = a := by simp [φ, ha]
        have e2 : φ b = b := by simp [φ, hb]
        rw [e1, e2]
        exact Relation.ReflTransGen.single hab
      · rw [SimpleGraph.edge_adj] at hab
        obtain ⟨hh, _⟩ := hab
        have hφy : φ y = y := by simp [φ]
        have hφv : φ v = y := by simp [φ]
        rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 : φ a = y := by rw [h1]; exact hφy
          have e2 : φ b = y := by rw [h2]; exact hφv
          rw [e1, e2]
        · have e1 : φ a = y := by rw [h1]; exact hφv
          have e2 : φ b = y := by rw [h2]; exact hφy
          rw [e1, e2]
    have e1 : φ v = y := by simp [φ]
    have e2 : φ z = z := by simp [φ, hvzne.symm]
    rw [e1, e2, ← SimpleGraph.reachable_iff_reflTransGen] at hlift
    exact hbr hlift
  have hQ : ((T₀ ⊔ SimpleGraph.edge y v) ⊔ SimpleGraph.edge v z).IsAcyclic :=
    SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hnr hT₁
  refine acyclic_of_le ?_ hQ
  intro a b hab
  rw [SimpleGraph.sup_adj, SimpleGraph.sup_adj]
  by_cases hav : a = v
  · rw [hav] at hab ⊢
    rcases hn b hab with h1 | h1
    · rw [h1]
      exact Or.inl (Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inr ⟨rfl, rfl⟩, hvyne⟩))
    · rw [h1]
      exact Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hvzne⟩)
  · by_cases hbv : b = v
    · rw [hbv] at hab ⊢
      rcases hn a hab.symm with h1 | h1
      · rw [h1]
        exact Or.inl (Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hvyne.symm⟩))
      · rw [h1]
        exact Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inr ⟨rfl, rfl⟩, hvzne.symm⟩)
    · refine Or.inl (Or.inl ?_)
      have hTab : T.Adj a b := by
        rw [hTdef, SimpleGraph.sup_adj]
        refine Or.inl ?_
        rw [delSet_adj]
        exact ⟨hab, hav, hbv⟩
      refine (SimpleGraph.sdiff_adj _ _ _ _).2 ⟨hTab, ?_⟩
      rw [SimpleGraph.fromEdgeSet_adj]
      rintro ⟨hmem, _⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnadj (h1 ▸ h2 ▸ hab)
      · exact hnadj (h1 ▸ h2 ▸ hab.symm)

/-- Replacing a vertex of degree two by a new vertex is a relabelling. -/
theorem acyclic_of_fresh {U : Type*} (S : SimpleGraph U) (Z : Set U) (v y z t : U)
    (hvy : S.Adj v y) (hvz : S.Adj v z)
    (hn : ∀ a, S.Adj v a → a = y ∨ a = z) (ht : ∀ a, ¬ S.Adj t a) (_htv : t ≠ v) (htZ : t ∉ Z)
    (h : (delSet (delSet S {v} ⊔ SimpleGraph.edge y t ⊔ SimpleGraph.edge t z) Z).IsAcyclic) :
    (delSet S Z).IsAcyclic := by
  classical
  set S' := delSet S {v} ⊔ SimpleGraph.edge y t ⊔ SimpleGraph.edge t z with hS'
  have hvyne : v ≠ y := S.ne_of_adj hvy
  have hvzne : v ≠ z := S.ne_of_adj hvz
  have hty : t ≠ y := fun e => ht v (e ▸ hvy.symm)
  have htz : t ≠ z := fun e => ht v (e ▸ hvz.symm)
  have hSy : S'.Adj t y := by
    rw [hS', SimpleGraph.sup_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      SimpleGraph.edge_adj]
    exact Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hty⟩)
  have hSz : S'.Adj t z := by
    rw [hS', SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, htz⟩
  let σ : U ≃ U := Equiv.swap v t
  let f : delSet S Z →g delSet S' Z :=
    { toFun := σ
      map_rel' := by
        intro a b hab
        rw [delSet_adj] at hab ⊢
        obtain ⟨hs, ha, hb⟩ := hab
        have hta : a ≠ t := fun e => ht b (e ▸ hs)
        have htb : b ≠ t := fun e => ht a (e ▸ hs.symm)
        by_cases hav : a = v
        · have hbv : b ≠ v := fun e => S.ne_of_adj hs (hav.trans e.symm)
          have e1 : σ a = t := by rw [hav]; exact Equiv.swap_apply_left v t
          have e2 : σ b = b := Equiv.swap_apply_of_ne_of_ne hbv htb
          rw [e1, e2]
          refine ⟨?_, htZ, hb⟩
          rcases hn b (hav ▸ hs) with rfl | rfl
          · exact hSy
          · exact hSz
        · by_cases hbv : b = v
          · have e1 : σ a = a := Equiv.swap_apply_of_ne_of_ne hav hta
            have e2 : σ b = t := by rw [hbv]; exact Equiv.swap_apply_left v t
            rw [e1, e2]
            refine ⟨?_, ha, htZ⟩
            rcases hn a (hbv ▸ hs.symm) with rfl | rfl
            · exact hSy.symm
            · exact hSz.symm
          · have e1 : σ a = a := Equiv.swap_apply_of_ne_of_ne hav hta
            have e2 : σ b = b := Equiv.swap_apply_of_ne_of_ne hbv htb
            rw [e1, e2]
            refine ⟨?_, ha, hb⟩
            rw [hS', SimpleGraph.sup_adj, SimpleGraph.sup_adj]
            refine Or.inl (Or.inl ?_)
            rw [delSet_adj]
            exact ⟨hs, hav, hbv⟩ }
  exact SimpleGraph.IsAcyclic.comap f (fun a b hab => σ.injective hab) h

/-- `S` is reduced to the empty graph by the steps of the peeling, the vertices cut being in `Z`. -/
inductive PeelOK {U : Type*} (Z : Set U) : SimpleGraph U → Prop
  /-- The empty graph is peeled. -/
  | empty : PeelOK Z ⊥
  /-- Step 1: a vertex with at most one neighbour is removed. -/
  | leaf (S : SimpleGraph U) (v : U) (hv : ∀ a b, S.Adj v a → S.Adj v b → a = b)
      (h : PeelOK Z (delSet S {v})) : PeelOK Z S
  /-- Step 2: a vertex of degree two with distinct, non-adjacent neighbours is removed and its neighbours are joined by an edge. -/
  | suppress (S : SimpleGraph U) (v y z : U) (hvy : S.Adj v y) (hvz : S.Adj v z) (hyz : y ≠ z)
      (hn : ∀ a, S.Adj v a → a = y ∨ a = z) (hnadj : ¬ S.Adj y z)
      (h : PeelOK Z (delSet S {v} ⊔ SimpleGraph.edge y z)) : PeelOK Z S
  /-- Step 2 when the neighbours are adjacent: the new edge is subdivided by an unused vertex, which stands for the parallel edge. -/
  | fresh (S : SimpleGraph U) (v y z t : U) (hvy : S.Adj v y) (hvz : S.Adj v z)
      (hn : ∀ a, S.Adj v a → a = y ∨ a = z) (ht : ∀ a, ¬ S.Adj t a) (htv : t ≠ v)
      (htZ : t ∉ Z)
      (h : PeelOK Z (delSet S {v} ⊔ SimpleGraph.edge y t ⊔ SimpleGraph.edge t z)) : PeelOK Z S
  /-- Steps 3 and 4: a vertex of `Z` is removed. -/
  | cut (S : SimpleGraph U) (b : U) (hb : b ∈ Z) (h : PeelOK Z (delSet S {b})) : PeelOK Z S

/-- A vertex with at most one neighbour outside `Z` can be added back. -/
theorem acyclic_leaf {U : Type*} (S : SimpleGraph U) (Z : Set U) (v : U)
    (hv : ∀ a b, S.Adj v a → S.Adj v b → a ∉ Z → b ∉ Z → a = b)
    (h : (delSet (delSet S {v}) Z).IsAcyclic) : (delSet S Z).IsAcyclic := by
  by_cases hvZ : v ∈ Z
  · rw [delSet_delSet S Z v hvZ] at h
    exact h
  · by_cases hex : ∃ a, S.Adj v a ∧ a ∉ Z
    · obtain ⟨a, hva, haZ⟩ := hex
      have hiso : ∀ x, ¬ (delSet (delSet S {v}) Z).Adj v x := by
        intro x hx
        rw [delSet_adj, delSet_adj] at hx
        exact hx.1.2.1 rfl
      refine acyclic_of_le ?_ (acyclic_pendant _ h v a hiso)
      intro x y hxy
      rw [delSet_adj] at hxy
      obtain ⟨hs, hx, hy⟩ := hxy
      rw [SimpleGraph.sup_adj]
      by_cases hxv : x = v
      · refine Or.inr ?_
        rw [SimpleGraph.edge_adj]
        have : y = a := hv y a (hxv ▸ hs) hva hy haZ
        exact ⟨Or.inl ⟨hxv, this⟩, S.ne_of_adj hs⟩
      · by_cases hyv : y = v
        · refine Or.inr ?_
          rw [SimpleGraph.edge_adj]
          have : x = a := hv x a (hyv ▸ hs.symm) hva hx haZ
          exact ⟨Or.inr ⟨this, hyv⟩, S.ne_of_adj hs⟩
        · refine Or.inl ?_
          rw [delSet_adj, delSet_adj]
          exact ⟨⟨hs, hxv, hyv⟩, hx, hy⟩
    · push Not at hex
      refine acyclic_of_le ?_ h
      intro x y hxy
      rw [delSet_adj] at hxy
      obtain ⟨hs, hx, hy⟩ := hxy
      have hxv : x ≠ v := by
        intro e
        exact hy (hex y (e ▸ hs))
      have hyv : y ≠ v := by
        intro e
        exact hx (hex x (e ▸ hs.symm))
      rw [delSet_adj, delSet_adj]
      exact ⟨⟨hs, hxv, hyv⟩, hx, hy⟩

/-- The suppression step, outside `Z`. -/
theorem acyclic_suppress_Z {U : Type*} (S : SimpleGraph U) (Z : Set U) (v y z : U)
    (hvy : S.Adj v y) (hvz : S.Adj v z) (hyz : y ≠ z)
    (hn : ∀ a, S.Adj v a → a = y ∨ a = z) (hnadj : ¬ S.Adj y z)
    (h : (delSet (delSet S {v} ⊔ SimpleGraph.edge y z) Z).IsAcyclic) :
    (delSet S Z).IsAcyclic := by
  have hle : delSet (delSet S {v}) Z ≤ delSet (delSet S {v} ⊔ SimpleGraph.edge y z) Z :=
    delSet_mono le_sup_left Z
  by_cases hvZ : v ∈ Z
  · rw [← delSet_delSet S Z v hvZ]
    exact acyclic_of_le hle h
  · by_cases hyz' : y ∈ Z ∨ z ∈ Z
    · refine acyclic_leaf S Z v ?_ (acyclic_of_le hle h)
      intro a b ha hb haZ hbZ
      rcases hn a ha with h1 | h1 <;> rcases hn b hb with h2 | h2
      · rw [h1, h2]
      · exfalso
        rcases hyz' with h3 | h3
        · exact haZ (by rw [h1]; exact h3)
        · exact hbZ (by rw [h2]; exact h3)
      · exfalso
        rcases hyz' with h3 | h3
        · exact hbZ (by rw [h2]; exact h3)
        · exact haZ (by rw [h1]; exact h3)
      · rw [h1, h2]
    · push Not at hyz'
      obtain ⟨hyZ, hzZ⟩ := hyz'
      have hvy' : (delSet S Z).Adj v y := (delSet_adj S Z v y).2 ⟨hvy, hvZ, hyZ⟩
      have hvz' : (delSet S Z).Adj v z := (delSet_adj S Z v z).2 ⟨hvz, hvZ, hzZ⟩
      have hn' : ∀ a, (delSet S Z).Adj v a → a = y ∨ a = z :=
        fun a ha => hn a ((delSet_adj S Z v a).1 ha).1
      have hnadj' : ¬ (delSet S Z).Adj y z := fun hh => hnadj ((delSet_adj S Z y z).1 hh).1
      refine acyclic_of_suppress (delSet S Z) v y z hvy' hvz' hyz hn' hnadj' ?_
      refine acyclic_of_le ?_ h
      intro a b hab
      rw [SimpleGraph.sup_adj] at hab
      rw [delSet_adj]
      rcases hab with hab | hab
      · rw [delSet_adj, delSet_adj] at hab
        obtain ⟨⟨hs, ha, hb⟩, hav, hbv⟩ := hab
        refine ⟨?_, ha, hb⟩
        rw [SimpleGraph.sup_adj]
        refine Or.inl ?_
        rw [delSet_adj]
        exact ⟨hs, hav, hbv⟩
      · refine ⟨?_, ?_⟩
        · rw [SimpleGraph.sup_adj]
          exact Or.inr hab
        · rw [SimpleGraph.edge_adj] at hab
          rcases hab.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact ⟨hyZ, hzZ⟩
          · rw [h1, h2]; exact ⟨hzZ, hyZ⟩

/-- The peeling leaves `S` acyclic outside `Z`. -/
theorem peel_acyclic {U : Type*} (Z : Set U) (S : SimpleGraph U) (h : PeelOK Z S) :
    (delSet S Z).IsAcyclic := by
  induction h with
  | empty =>
      refine acyclic_of_le ?_ SimpleGraph.isAcyclic_bot
      intro a b hab
      rw [delSet_adj] at hab
      exact ((SimpleGraph.bot_adj a b).1 hab.1).elim
  | leaf S v hv _ ih => exact acyclic_leaf S Z v (fun a b ha hb _ _ => hv a b ha hb) ih
  | suppress S v y z hvy hvz hyz hn hnadj _ ih =>
      exact acyclic_suppress_Z S Z v y z hvy hvz hyz hn hnadj ih
  | fresh S v y z t hvy hvz hn ht htv htZ _ ih =>
      exact acyclic_of_fresh S Z v y z t hvy hvz hn ht htv htZ ih
  | cut S b hb _ ih =>
      rw [delSet_delSet S Z b hb] at ih
      exact ih

/-- If the peeling of `G` succeeds with the cut vertices in `X`, then `G - X` is a forest. -/
theorem forestOutside_of_peel {V : Type*} (G : SimpleGraph V) (X : Finset V)
    (h : PeelOK ((Sum.inl '' (X : Set V)) : Set (V ⊕ ℕ)) (G.map Function.Embedding.inl)) :
    ForestOutside G X := by
  have hac := peel_acyclic _ _ h
  let f : G.induce {v | v ∉ X} →g delSet (G.map Function.Embedding.inl)
      ((Sum.inl '' (X : Set V)) : Set (V ⊕ ℕ)) :=
    { toFun := fun x => Sum.inl x.1
      map_rel' := by
        intro a b hab
        rw [delSet_adj]
        refine ⟨?_, ?_, ?_⟩
        · exact (SimpleGraph.map_adj_apply (f := Function.Embedding.inl)).2 hab
        · rintro ⟨w, hw, hwe⟩
          have hwa : w = a.1 := Sum.inl_injective hwe
          exact a.2 (hwa ▸ hw)
        · rintro ⟨w, hw, hwe⟩
          have hwb : w = b.1 := Sum.inl_injective hwe
          exact b.2 (hwb ▸ hw) }
  exact SimpleGraph.IsAcyclic.comap f
    (fun a b hab => Subtype.ext (Sum.inl_injective hab)) hac

end Vega
