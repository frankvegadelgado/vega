module

public import Mathlib
public import Vega.Basic

@[expose] public section

/-!
# Dominating Set on `k`-regular triangle-free graphs, for odd `k`

This file formalizes a reduction that maps a triangle-free graph `G` whose vertices have at most
`k` neighbours (`k` odd, `k ≥ 3`) to a `k`-regular triangle-free graph `G'` whose domination
number is the domination number of `G` plus twice the number of attached gadgets.

* `attach G Q P w`: the graph `G` together with one copy of the gadget `Q` for every index `i`;
  the copy `i` is joined to the vertex `w i` of `G` through the vertices of `Q` that satisfy `P`
  (the ports).
* `IsGadget Q P c₁ c₂`: the two vertices `c₁ ≠ c₂` dominate `Q`, no single vertex dominates the
  vertices of `Q` that are not ports, and no pair that contains a port dominates `Q`.
* `attach_upper`, `attach_lower`, `attach_yes_iff`: for such a gadget,
  `γ(attach G Q P w) = γ(G) + 2 |ι|`.
* `attach_noTriangle`, `vdeg_attach_inl`, `vdeg_attach_inr`: triangles and numbers of neighbours
  in `attach G Q P w`.
* `TGadget`: `K₃,₃` minus an edge `xz`, plus a vertex `a` adjacent to `x` and `z`; the port is
  `a`. Every vertex has three neighbours once `a` is joined to a vertex of `G`.
* `HGadget k`: two sides `x₁..x_k`, `z₁..z_k` with `xᵢ ~ zⱼ` unless `i = j < k`, plus `a`
  adjacent to `x₁..x_{k-1}` and `b` adjacent to `z₁..z_{k-1}`; the ports are `a` and `b`. Every
  vertex has `k` neighbours once `a` and `b` are joined to a vertex of `G`.
* `parityFix G`: a copy of `TGadget` is attached to every vertex with an even number of
  neighbours; afterwards every vertex has an odd number of neighbours, at most `k`.
* `regularize k G`: `(k - deg v) / 2` copies of `HGadget k` are attached to every vertex `v`.
* `oddRegular_reduction`: for odd `k ≥ 3`, the graph `regularize k (parityFix G)` is `k`-regular
  and triangle-free, and `γ(G) ≤ b` exactly when its domination number is at most `b` plus twice
  the number of gadgets.

* `subdivide G`: every edge `uv` is replaced by a path with six new vertices; the result has no
  triangle, no vertex gains neighbours, and `γ(subdivide G) = γ(G) + |DartOf G|`
  (`subdivide_yes_iff`), where `DartOf G` is the set of ordered pairs of adjacent vertices.
* `maxDegree_oddRegular_reduction`: for odd `k ≥ 3` and any graph `G` in which every vertex has
  at most `k` neighbours, `regularize k (parityFix (subdivide G))` is `k`-regular and
  triangle-free, and `γ(G) ≤ b` exactly when its domination number is at most `b` plus
  `|DartOf G|` plus twice the number of gadgets.

Source of the case `k = 3` (the gadget `TGadget`):
https://cs.stackexchange.com/questions/117567

## Published results on the source problem and on neighbouring problems

* Chlebík and Chlebíková, *Approximation hardness of dominating set problems in bounded degree
  graphs*, Information and Computation 206(11), 2008, 1264–1275, Theorem 6: Minimum Dominating
  Set is NP-hard to approximate within `391/390` on bipartite graphs of maximum degree 3. These
  graphs are triangle-free with at most `k` neighbours per vertex for every `k ≥ 3`, so they are
  inputs of `oddRegular_reduction`. https://doi.org/10.1016/j.ic.2008.07.003
* *NP-completeness of the independent dominating set problem in the class of cubic planar
  bipartite graphs*, Journal of Applied and Industrial Mathematics, 2020 (its abstract):
  the dominating set problem is NP-complete on cubic bipartite graphs (the case `k = 3`).
  https://doi.org/10.1134/S1990478920020131
* Total Domination and CD-Coloring are NP-complete on triangle-free `d`-regular graphs for every
  fixed `d ≥ 3` (arXiv:2307.12073, Theorem 1 and Corollary 2), by gadgets attached to bipartite
  graphs of maximum degree 3; for even `d` the gadgets there are shared along a pairing of the
  vertices.
-/

namespace Vega

/-! ## Triangles and numbers of neighbours -/

/-- The graph has no triangle. -/
def NoTriangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c → False

/-- A graph with a proper colouring by two colours has no triangle. -/
theorem noTriangle_of_coloring {V : Type*} (G : SimpleGraph V) (f : V → Bool)
    (h : ∀ u v : V, G.Adj u v → f u ≠ f v) : NoTriangle G := by
  intro a b c hab hbc hac
  have hB : ∀ p q r : Bool, p ≠ q → q ≠ r → p ≠ r → False := by decide
  exact hB (f a) (f b) (f c) (h a b hab) (h b c hbc) (h a c hac)

open scoped Classical in
/-- The number of neighbours of a vertex. -/
noncomputable def vdeg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (Finset.univ.filter (fun (u : V) => G.Adj v u)).card

open scoped Classical in
/-- The neighbours of a vertex form a finite set with `vdeg G v` elements. -/
theorem vdeg_spec {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    ∃ N : Finset V, (∀ u : V, u ∈ N ↔ G.Adj v u) ∧ N.card = vdeg G v :=
  ⟨Finset.univ.filter (fun (u : V) => G.Adj v u),
    fun (u : V) => ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩⟩, rfl⟩

/-- Any finite set that lists the neighbours of `v` has `vdeg G v` elements. -/
theorem vdeg_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (N : Finset V)
    (hN : ∀ u : V, u ∈ N ↔ G.Adj v u) : vdeg G v = N.card := by
  obtain ⟨M, hM, hc⟩ := vdeg_spec G v
  have e : M = N := Finset.ext (fun (u : V) => (hM u).trans (hN u).symm)
  rw [← hc, e]

/-! ## Attaching copies of a gadget -/

/-- The relation behind `attach`. -/
def attachRel {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop)
    (w : ι → V) : V ⊕ (ι × W) → V ⊕ (ι × W) → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl u, Sum.inr (i, x) => w i = u ∧ P x
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr (i, x), Sum.inr (j, y) => i = j ∧ Q.Adj x y

/-- The graph `G` with one copy of `Q` for every index `i`; in the copy `i`, the vertices that
satisfy `P` (the ports) are joined to the vertex `w i` of `G`. -/
def attach {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop)
    (w : ι → V) : SimpleGraph (V ⊕ (ι × W)) :=
  SimpleGraph.fromRel (attachRel G Q P w)

/-- Two vertices of `G` are adjacent in `attach` exactly when they are adjacent in `G`. -/
theorem attach_adj_inl_inl {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W)
    (P : W → Prop) (w : ι → V) (u v : V) :
    (attach G Q P w).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := by
  unfold attach
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · have h' : G.Adj v u := h
      exact h'.symm
  · intro h
    exact ⟨fun he => G.ne_of_adj h (Sum.inl.inj he), Or.inl h⟩

/-- A vertex `u` of `G` is adjacent to the vertex `x` of the copy `i` exactly when `u = w i` and
`x` is a port. -/
theorem attach_adj_inl_inr {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W)
    (P : W → Prop) (w : ι → V) (u : V) (i : ι) (x : W) :
    (attach G Q P w).Adj (Sum.inl u) (Sum.inr (i, x)) ↔ (w i = u ∧ P x) := by
  unfold attach
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact (h : False).elim
  · intro h
    exact ⟨fun he => by cases he, Or.inl h⟩

/-- The symmetric form of `attach_adj_inl_inr`. -/
theorem attach_adj_inr_inl {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W)
    (P : W → Prop) (w : ι → V) (i : ι) (x : W) (u : V) :
    (attach G Q P w).Adj (Sum.inr (i, x)) (Sum.inl u) ↔ (w i = u ∧ P x) :=
  (SimpleGraph.adj_comm _ _ _).trans (attach_adj_inl_inr G Q P w u i x)

/-- Two gadget vertices are adjacent exactly when they lie in the same copy and are adjacent in
the gadget. -/
theorem attach_adj_inr_inr {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W)
    (P : W → Prop) (w : ι → V) (i : ι) (x : W) (j : ι) (y : W) :
    (attach G Q P w).Adj (Sum.inr (i, x)) (Sum.inr (j, y)) ↔ (i = j ∧ Q.Adj x y) := by
  unfold attach
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · have h' : j = i ∧ Q.Adj y x := h
      exact ⟨h'.1.symm, h'.2.symm⟩
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro he
    have hp : (i, x) = (j, y) := Sum.inr.inj he
    exact Q.ne_of_adj h.2 (Prod.mk.inj hp).2

/-- If `G` and the gadget have no triangle and no two ports are adjacent, then `attach` has no
triangle. -/
theorem attach_noTriangle {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W)
    (P : W → Prop) (w : ι → V) (hG : NoTriangle G) (hQ : NoTriangle Q)
    (hP : ∀ x y : W, P x → P y → ¬ Q.Adj x y) : NoTriangle (attach G Q P w) := by
  intro a b c hab hbc hac
  rcases a with u | ⟨i, x⟩
  · rcases b with v | ⟨j, y⟩
    · rcases c with t | ⟨l, z⟩
      · exact hG u v t ((attach_adj_inl_inl G Q P w u v).mp hab)
          ((attach_adj_inl_inl G Q P w v t).mp hbc) ((attach_adj_inl_inl G Q P w u t).mp hac)
      · have h1 := (attach_adj_inl_inr G Q P w v l z).mp hbc
        have h2 := (attach_adj_inl_inr G Q P w u l z).mp hac
        have huv := (attach_adj_inl_inl G Q P w u v).mp hab
        exact G.ne_of_adj huv (h2.1.symm.trans h1.1)
    · rcases c with t | ⟨l, z⟩
      · have h1 := (attach_adj_inl_inr G Q P w u j y).mp hab
        have h2 := (attach_adj_inr_inl G Q P w j y t).mp hbc
        have hut := (attach_adj_inl_inl G Q P w u t).mp hac
        exact G.ne_of_adj hut (h1.1.symm.trans h2.1)
      · have h1 := (attach_adj_inl_inr G Q P w u j y).mp hab
        have h2 := (attach_adj_inr_inr G Q P w j y l z).mp hbc
        have h3 := (attach_adj_inl_inr G Q P w u l z).mp hac
        exact hP y z h1.2 h3.2 h2.2
  · rcases b with v | ⟨j, y⟩
    · rcases c with t | ⟨l, z⟩
      · have h1 := (attach_adj_inr_inl G Q P w i x v).mp hab
        have h2 := (attach_adj_inr_inl G Q P w i x t).mp hac
        have hvt := (attach_adj_inl_inl G Q P w v t).mp hbc
        exact G.ne_of_adj hvt (h1.1.symm.trans h2.1)
      · have h1 := (attach_adj_inr_inl G Q P w i x v).mp hab
        have h2 := (attach_adj_inl_inr G Q P w v l z).mp hbc
        have h3 := (attach_adj_inr_inr G Q P w i x l z).mp hac
        exact hP x z h1.2 h2.2 h3.2
    · rcases c with t | ⟨l, z⟩
      · have h1 := (attach_adj_inr_inr G Q P w i x j y).mp hab
        have h2 := (attach_adj_inr_inl G Q P w j y t).mp hbc
        have h3 := (attach_adj_inr_inl G Q P w i x t).mp hac
        exact hP x y h3.2 h2.2 h1.2
      · have h1 := (attach_adj_inr_inr G Q P w i x j y).mp hab
        have h2 := (attach_adj_inr_inr G Q P w j y l z).mp hbc
        have h3 := (attach_adj_inr_inr G Q P w i x l z).mp hac
        exact hQ x y z h1.2 h2.2 h3.2

/-- The number of neighbours of a vertex `u` of `G` in `attach`: its neighbours in `G` plus the
ports of the copies attached to `u`. `F` lists these copies and `Pf` lists the ports. -/
theorem vdeg_attach_inl {V ι W : Type*} [Fintype V] [Fintype ι] [Fintype W]
    (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop) (w : ι → V) (u : V)
    (F : Finset ι) (hF : ∀ i : ι, i ∈ F ↔ w i = u)
    (Pf : Finset W) (hPf : ∀ x : W, x ∈ Pf ↔ P x) :
    vdeg (attach G Q P w) (Sum.inl u) = vdeg G u + F.card * Pf.card := by
  obtain ⟨N, hN, hc⟩ := vdeg_spec G u
  have hM : ∀ q : V ⊕ (ι × W),
      q ∈ N.disjSum (F ×ˢ Pf) ↔ (attach G Q P w).Adj (Sum.inl u) q := by
    intro q
    rcases q with v | ⟨i, x⟩
    · rw [Finset.inl_mem_disjSum, attach_adj_inl_inl]
      exact hN v
    · rw [Finset.inr_mem_disjSum, attach_adj_inl_inr]
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
        exact ⟨(hF i).mp h1, (hPf x).mp h2⟩
      · rintro ⟨h1, h2⟩
        exact Finset.mem_product.mpr ⟨(hF i).mpr h1, (hPf x).mpr h2⟩
  rw [vdeg_eq_card (attach G Q P w) (Sum.inl u) _ hM, Finset.card_disjSum, Finset.card_product,
    hc]

/-- The number of neighbours of the vertex `x` of the copy `i` in `attach`: its neighbours in the
gadget plus the vertex `w i` when `x` is a port. `A` lists the neighbours of `x` in `G`. -/
theorem vdeg_attach_inr {V ι W : Type*} [Fintype V] [Fintype ι] [Fintype W]
    (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop) (w : ι → V) (i : ι) (x : W)
    (A : Finset V) (hA : ∀ v : V, v ∈ A ↔ (w i = v ∧ P x)) :
    vdeg (attach G Q P w) (Sum.inr (i, x)) = A.card + vdeg Q x := by
  obtain ⟨N, hN, hc⟩ := vdeg_spec Q x
  have hM : ∀ q : V ⊕ (ι × W),
      q ∈ A.disjSum (({i} : Finset ι) ×ˢ N) ↔ (attach G Q P w).Adj (Sum.inr (i, x)) q := by
    intro q
    rcases q with v | ⟨j, y⟩
    · rw [Finset.inl_mem_disjSum, attach_adj_inr_inl]
      exact hA v
    · rw [Finset.inr_mem_disjSum, attach_adj_inr_inr]
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
        exact ⟨(Finset.mem_singleton.mp h1).symm, (hN y).mp h2⟩
      · rintro ⟨h1, h2⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h1.symm, (hN y).mpr h2⟩
  rw [vdeg_eq_card (attach G Q P w) (Sum.inr (i, x)) _ hM, Finset.card_disjSum,
    Finset.card_product, Finset.card_singleton, one_mul, hc]

/-- The properties of a gadget `Q` with ports `P`: the two distinct vertices `c₁`, `c₂` dominate
`Q` and `c₁` is not a port; for every vertex `y` some vertex that is not a port is neither `y` nor
a neighbour of `y`; for every port `p` and every vertex `y` some vertex is neither `p`, nor `y`,
nor a neighbour of one of them. -/
structure IsGadget {W : Type*} (Q : SimpleGraph W) (P : W → Prop) (c₁ c₂ : W) : Prop where
  ne : c₁ ≠ c₂
  inner : ¬ P c₁
  dom : ∀ x : W, x = c₁ ∨ x = c₂ ∨ Q.Adj c₁ x ∨ Q.Adj c₂ x
  single : ∀ y : W, ∃ t : W, ¬ P t ∧ t ≠ y ∧ ¬ Q.Adj y t
  pair : ∀ p y : W, P p → ∃ t : W, t ≠ p ∧ t ≠ y ∧ ¬ Q.Adj p t ∧ ¬ Q.Adj y t

/-- A dominating set of `G` together with the two vertices `c₁`, `c₂` of every copy dominates
`attach`. -/
theorem attach_upper {V ι W : Type*} [Fintype V] [Fintype ι] [Fintype W]
    (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop) (w : ι → V) (c₁ c₂ : W)
    (hg : IsGadget Q P c₁ c₂) (B : Finset V) (hB : IsDominating G B) :
    ∃ D : Finset (V ⊕ (ι × W)), IsDominating (attach G Q P w) D ∧
      D.card ≤ B.card + 2 * Fintype.card ι := by
  classical
  refine ⟨B.disjSum ((Finset.univ : Finset ι) ×ˢ ({c₁, c₂} : Finset W)), ?_, ?_⟩
  · intro q
    rcases q with u | ⟨i, x⟩
    · rcases hB u with h | ⟨v, hv, hadj⟩
      · exact Or.inl (Finset.inl_mem_disjSum.mpr h)
      · exact Or.inr ⟨Sum.inl v, Finset.inl_mem_disjSum.mpr hv,
          (attach_adj_inl_inl G Q P w v u).mpr hadj⟩
    · have h1 : (Sum.inr (i, c₁) : V ⊕ (ι × W)) ∈
          B.disjSum ((Finset.univ : Finset ι) ×ˢ ({c₁, c₂} : Finset W)) :=
        Finset.inr_mem_disjSum.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_univ i, Finset.mem_insert_self c₁ {c₂}⟩)
      have h2 : (Sum.inr (i, c₂) : V ⊕ (ι × W)) ∈
          B.disjSum ((Finset.univ : Finset ι) ×ˢ ({c₁, c₂} : Finset W)) :=
        Finset.inr_mem_disjSum.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_univ i, Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)⟩)
      rcases hg.dom x with h | h | h | h
      · left
        rw [h]
        exact h1
      · left
        rw [h]
        exact h2
      · exact Or.inr ⟨Sum.inr (i, c₁), h1, (attach_adj_inr_inr G Q P w i c₁ i x).mpr ⟨rfl, h⟩⟩
      · exact Or.inr ⟨Sum.inr (i, c₂), h2, (attach_adj_inr_inr G Q P w i c₂ i x).mpr ⟨rfl, h⟩⟩
  · rw [Finset.card_disjSum, Finset.card_product, Finset.card_univ, Finset.card_pair hg.ne]
    omega

/-- From a dominating set `D` of `attach`, a dominating set of `G` with at least `2 |ι|` fewer
vertices: the vertices of `D` in `G`, plus `w i` for every copy `i` in which `D` contains a port
while `w i ∉ D`. Every copy contains at least two vertices of `D`, and at least three in the
second case. -/
theorem attach_lower {V ι W : Type*} [Fintype V] [Fintype ι] [Fintype W]
    (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop) (w : ι → V) (c₁ c₂ : W)
    (hg : IsGadget Q P c₁ c₂) (D : Finset (V ⊕ (ι × W)))
    (hD : IsDominating (attach G Q P w) D) :
    ∃ B : Finset V, IsDominating G B ∧ B.card + 2 * Fintype.card ι ≤ D.card := by
  classical
  have hstep : ∀ (i : ι) (t : W), (¬ P t ∨ (Sum.inl (w i) : V ⊕ (ι × W)) ∉ D) →
      ∃ e : W, (Sum.inr (i, e) : V ⊕ (ι × W)) ∈ D ∧ (e = t ∨ Q.Adj e t) := by
    intro i t hcond
    rcases hD (Sum.inr (i, t)) with h | ⟨d, hd, hadj⟩
    · exact ⟨t, h, Or.inl rfl⟩
    · rcases d with u | ⟨j, e⟩
      · obtain ⟨hw, hPt⟩ := (attach_adj_inl_inr G Q P w u i t).mp hadj
        rcases hcond with hc | hc
        · exact absurd hPt hc
        · rw [hw] at hc
          exact absurd hd hc
      · obtain ⟨hji, hQ⟩ := (attach_adj_inr_inr G Q P w j e i t).mp hadj
        rw [hji] at hd
        exact ⟨e, hd, Or.inr hQ⟩
  obtain ⟨DL, hDL⟩ : ∃ DL : Finset V, ∀ v : V, v ∈ DL ↔ (Sum.inl v : V ⊕ (ι × W)) ∈ D :=
    ⟨Finset.univ.filter (fun (v : V) => (Sum.inl v : V ⊕ (ι × W)) ∈ D),
      fun (v : V) => ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩⟩⟩
  obtain ⟨DR, hDR⟩ : ∃ DR : Finset (ι × W),
      ∀ p : ι × W, p ∈ DR ↔ (Sum.inr p : V ⊕ (ι × W)) ∈ D :=
    ⟨Finset.univ.filter (fun (p : ι × W) => (Sum.inr p : V ⊕ (ι × W)) ∈ D),
      fun (p : ι × W) => ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩⟩⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset ι, ∀ i : ι, i ∈ J ↔
      ((∃ x : W, (Sum.inr (i, x) : V ⊕ (ι × W)) ∈ D ∧ P x) ∧
        (Sum.inl (w i) : V ⊕ (ι × W)) ∉ D) :=
    ⟨Finset.univ.filter (fun (i : ι) =>
        (∃ x : W, (Sum.inr (i, x) : V ⊕ (ι × W)) ∈ D ∧ P x) ∧
          (Sum.inl (w i) : V ⊕ (ι × W)) ∉ D),
      fun (i : ι) => ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩⟩
  -- the set dominates `G`
  have hBdom : IsDominating G (DL ∪ J.image w) := by
    intro u
    rcases hD (Sum.inl u) with h | ⟨d, hd, hadj⟩
    · exact Or.inl (Finset.mem_union.mpr (Or.inl ((hDL u).mpr h)))
    · rcases d with v | ⟨i, x⟩
      · exact Or.inr ⟨v, Finset.mem_union.mpr (Or.inl ((hDL v).mpr hd)),
          (attach_adj_inl_inl G Q P w v u).mp hadj⟩
      · obtain ⟨hw, hPx⟩ := (attach_adj_inr_inl G Q P w i x u).mp hadj
        left
        by_cases hc : (Sum.inl (w i) : V ⊕ (ι × W)) ∈ D
        · rw [hw] at hc
          exact Finset.mem_union.mpr (Or.inl ((hDL u).mpr hc))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
            ⟨i, (hJ i).mpr ⟨⟨x, hd, hPx⟩, hc⟩, hw⟩))
  -- every copy contains two vertices of `D`, and three when `i ∈ J`
  have hfib : ∀ i : ι, 2 + (if i ∈ J then 1 else 0) ≤
      (DR.filter (fun (p : ι × W) => p.1 = i)).card := by
    intro i
    have hmem : ∀ e : W, (Sum.inr (i, e) : V ⊕ (ι × W)) ∈ D →
        (i, e) ∈ DR.filter (fun (p : ι × W) => p.1 = i) :=
      fun (e : W) he => Finset.mem_filter.mpr ⟨(hDR (i, e)).mpr he, rfl⟩
    obtain ⟨e1, he1, -⟩ := hstep i c₁ (Or.inl hg.inner)
    obtain ⟨t1, ht1P, ht1ne, ht1adj⟩ := hg.single e1
    obtain ⟨e2, he2, he2t⟩ := hstep i t1 (Or.inl ht1P)
    have h12 : e2 ≠ e1 := by
      intro h
      rw [h] at he2t
      rcases he2t with h' | h'
      · exact ht1ne h'.symm
      · exact ht1adj h'
    split_ifs with hiJ
    · obtain ⟨⟨p, hpD, hpP⟩, hw⟩ := (hJ i).mp hiJ
      obtain ⟨t2, ht2p, -, ht2adj, -⟩ := hg.pair p p hpP
      obtain ⟨f2, hf2, hf2t⟩ := hstep i t2 (Or.inr hw)
      have hf2p : f2 ≠ p := by
        intro h
        rw [h] at hf2t
        rcases hf2t with h' | h'
        · exact ht2p h'.symm
        · exact ht2adj h'
      obtain ⟨t3, ht3p, ht3f, ht3adjp, ht3adjf⟩ := hg.pair p f2 hpP
      obtain ⟨f3, hf3, hf3t⟩ := hstep i t3 (Or.inr hw)
      have hf3p : f3 ≠ p := by
        intro h
        rw [h] at hf3t
        rcases hf3t with h' | h'
        · exact ht3p h'.symm
        · exact ht3adjp h'
      have hf3f : f3 ≠ f2 := by
        intro h
        rw [h] at hf3t
        rcases hf3t with h' | h'
        · exact ht3f h'.symm
        · exact ht3adjf h'
      have n1 : ((i, p) : ι × W) ≠ (i, f2) := fun h => hf2p (Prod.mk.inj h).2.symm
      have n2 : ((i, p) : ι × W) ≠ (i, f3) := fun h => hf3p (Prod.mk.inj h).2.symm
      have n3 : ((i, f2) : ι × W) ≠ (i, f3) := fun h => hf3f (Prod.mk.inj h).2.symm
      have h3 : 2 < (DR.filter (fun (p : ι × W) => p.1 = i)).card := by
        first
          | exact Finset.two_lt_card.mpr
              ⟨(i, p), hmem p hpD, (i, f2), hmem f2 hf2, (i, f3), hmem f3 hf3, n1, n2, n3⟩
          | exact Finset.two_lt_card_iff.mpr
              ⟨(i, p), (i, f2), (i, f3), hmem p hpD, hmem f2 hf2, hmem f3 hf3, n1, n2, n3⟩
      omega
    · have n0 : ((i, e2) : ι × W) ≠ (i, e1) := fun h => h12 (Prod.mk.inj h).2
      have h2 : 1 < (DR.filter (fun (p : ι × W) => p.1 = i)).card := by
        first
          | exact Finset.one_lt_card.mpr ⟨(i, e2), hmem e2 he2, (i, e1), hmem e1 he1, n0⟩
          | exact Finset.one_lt_card_iff.mpr ⟨(i, e2), (i, e1), hmem e2 he2, hmem e1 he1, n0⟩
      omega
  -- counting
  have hDRcard : DR.card = ∑ i : ι, (DR.filter (fun (p : ι × W) => p.1 = i)).card := by
    first
      | exact Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ p.1)
      | exact Finset.card_eq_sum_card_fiberwise (by intro p _; simp)
  have hsum : ∑ i : ι, (2 + (if i ∈ J then 1 else 0)) ≤
      ∑ i : ι, (DR.filter (fun (p : ι × W) => p.1 = i)).card :=
    Finset.sum_le_sum (fun i _ => hfib i)
  have hJsum : ∑ i : ι, (if i ∈ J then 1 else 0) = J.card := by
    have e : Finset.univ.filter (fun (i : ι) => i ∈ J) = J := by
      ext i
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
    first
      | rw [← Finset.card_filter, e]
      | simp
  have hleft : ∑ i : ι, (2 + (if i ∈ J then 1 else 0)) = 2 * Fintype.card ι + J.card := by
    rw [Finset.sum_add_distrib, hJsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  have hB1 : (DL ∪ J.image w).card ≤ DL.card + J.card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _)
  have hsplit : DL.card + DR.card = D.card := by
    have e : DL.disjSum DR = D := by
      ext q
      rcases q with v | p
      · rw [Finset.inl_mem_disjSum]
        exact hDL v
      · rw [Finset.inr_mem_disjSum]
        exact hDR p
    rw [← e, Finset.card_disjSum]
  refine ⟨DL ∪ J.image w, hBdom, ?_⟩
  omega

/-- For a gadget, `γ(attach G Q P w) ≤ b + 2 |ι|` exactly when `γ(G) ≤ b`. -/
theorem attach_yes_iff {V ι W : Type*} [Fintype V] [Fintype ι] [Fintype W]
    (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop) (w : ι → V) (c₁ c₂ : W)
    (hg : IsGadget Q P c₁ c₂) (b : ℕ) :
    (∃ D : Finset (V ⊕ (ι × W)), IsDominating (attach G Q P w) D ∧
        D.card ≤ b + 2 * Fintype.card ι) ↔
      ∃ B : Finset V, IsDominating G B ∧ B.card ≤ b := by
  constructor
  · rintro ⟨D, hD, hcard⟩
    obtain ⟨B, hB, hle⟩ := attach_lower G Q P w c₁ c₂ hg D hD
    exact ⟨B, hB, by omega⟩
  · rintro ⟨B, hB, hcard⟩
    obtain ⟨D, hD, hle⟩ := attach_upper G Q P w c₁ c₂ hg B hB
    exact ⟨D, hD, by omega⟩

/-! ## The gadget with one port -/

/-- The edges of `TGadget`: `0 = a`, `1 = x`, `2 = z`, and `{1, 3, 4}`, `{2, 5, 6}` are the two
sides of `K₃,₃` (the edge `xz` is removed). -/
def tEdges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 5), (1, 6), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6)]

/-- Adjacency of `TGadget` as a Boolean. -/
def tAdjB (a b : Fin 7) : Bool :=
  tEdges.contains (a.1, b.1) || tEdges.contains (b.1, a.1)

/-- `K₃,₃` minus the edge `xz`, plus the vertex `a = 0` adjacent to `x` and `z`. -/
def TGadget : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel (fun (a b : Fin 7) => tAdjB a b = true)

theorem tAdjB_symm : ∀ a b : Fin 7, tAdjB a b = tAdjB b a := by decide

theorem tAdjB_irrefl : ∀ a : Fin 7, tAdjB a a = false := by decide

theorem tGadget_adj (a b : Fin 7) : TGadget.Adj a b ↔ tAdjB a b = true := by
  unfold TGadget
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · have h' : tAdjB b a = true := h
      rw [tAdjB_symm a b]
      exact h'
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro he
    rw [he, tAdjB_irrefl b] at h
    cases h

theorem tDom : ∀ q : Fin 7, q = 1 ∨ q = 2 ∨ tAdjB 1 q = true ∨ tAdjB 2 q = true := by decide

theorem tSingle : ∀ y : Fin 7, ∃ t : Fin 7, t ≠ 0 ∧ t ≠ y ∧ tAdjB y t = false := by decide

theorem tPair : ∀ y : Fin 7, ∃ t : Fin 7,
    t ≠ 0 ∧ t ≠ y ∧ tAdjB 0 t = false ∧ tAdjB y t = false := by decide

theorem tNoTri : ∀ a b c : Fin 7,
    tAdjB a b = true → tAdjB b c = true → tAdjB a c = true → False := by decide

theorem tDeg : ∀ v : Fin 7,
    (Finset.univ.filter (fun (u : Fin 7) => tAdjB v u = true)).card =
      if v = 0 then 2 else 3 := by
  first
    | decide
    | (intro v; fin_cases v <;> rfl)

/-- `TGadget` with the port `a = 0` is a gadget; `x = 1` and `z = 2` dominate it. -/
theorem tGadget_isGadget : IsGadget TGadget (fun (q : Fin 7) => q = 0) 1 2 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : (1 : Fin 7) = 0 := h
    exact absurd h' (by decide)
  · intro x
    rcases tDom x with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ((tGadget_adj 1 x).mpr h)))
    · exact Or.inr (Or.inr (Or.inr ((tGadget_adj 2 x).mpr h)))
  · intro y
    obtain ⟨t, h0, hy, hadj⟩ := tSingle y
    refine ⟨t, h0, hy, ?_⟩
    intro h
    rw [tGadget_adj, hadj] at h
    cases h
  · intro p y hp
    have hp' : p = 0 := hp
    obtain ⟨t, h0, hy, ha, hya⟩ := tPair y
    refine ⟨t, ?_, hy, ?_, ?_⟩
    · rw [hp']
      exact h0
    · intro h
      rw [hp', tGadget_adj, ha] at h
      cases h
    · intro h
      rw [tGadget_adj, hya] at h
      cases h

theorem tGadget_noTriangle : NoTriangle TGadget :=
  fun (a b c : Fin 7) hab hbc hac =>
    tNoTri a b c ((tGadget_adj a b).mp hab) ((tGadget_adj b c).mp hbc) ((tGadget_adj a c).mp hac)

theorem tGadget_ports (x y : Fin 7) (hx : x = 0) (hy : y = 0) : ¬ TGadget.Adj x y :=
  fun h => TGadget.ne_of_adj h (hx.trans hy.symm)

theorem vdeg_tGadget (v : Fin 7) : vdeg TGadget v = if v = 0 then 2 else 3 := by
  rw [vdeg_eq_card TGadget v (Finset.univ.filter (fun (u : Fin 7) => tAdjB v u = true))
    (fun (u : Fin 7) => by
      rw [Finset.mem_filter, tGadget_adj]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ u, h⟩⟩)]
  exact tDeg v

/-- The port of `TGadget` has two neighbours in the gadget. -/
theorem vdeg_tGadget_zero : vdeg TGadget 0 = 2 :=
  (vdeg_tGadget 0).trans (by decide)

/-- Every other vertex of `TGadget` has three neighbours. -/
theorem vdeg_tGadget_ne (x : Fin 7) (hx : x ≠ 0) : vdeg TGadget x = 3 := by
  have h := vdeg_tGadget x
  split_ifs at h with h0
  · exact absurd h0 hx
  · exact h

/-! ## The gadget with two ports -/

/-- The vertices of `HGadget k`: `xᵢ = inl (inl i)`, `zⱼ = inl (inr j)`, `a = inr false`,
`b = inr true`. -/
abbrev HV (k : ℕ) : Type := (Fin k ⊕ Fin k) ⊕ Bool

/-- The relation behind `HGadget`: `xᵢ ~ zⱼ` unless `i = j` is not the last index; `a ~ xᵢ` and
`b ~ zⱼ` for every index but the last. -/
def hRel (k : ℕ) : HV k → HV k → Prop
  | Sum.inl (Sum.inl i), Sum.inl (Sum.inr j) => i ≠ j ∨ i.1 + 1 = k
  | Sum.inr false, Sum.inl (Sum.inl i) => i.1 + 1 < k
  | Sum.inr true, Sum.inl (Sum.inr j) => j.1 + 1 < k
  | _, _ => False

/-- The gadget with two ports. -/
def HGadget (k : ℕ) : SimpleGraph (HV k) :=
  SimpleGraph.fromRel (hRel k)

/-- The ports of `HGadget k` are `a` and `b`. -/
def hPort (k : ℕ) : HV k → Prop
  | Sum.inr _ => True
  | Sum.inl _ => False

/-- A proper colouring of `HGadget k` by two colours. -/
def hSide (k : ℕ) : HV k → Bool
  | Sum.inl (Sum.inl _) => false
  | Sum.inl (Sum.inr _) => true
  | Sum.inr false => true
  | Sum.inr true => false

theorem hRel_side (k : ℕ) (u v : HV k) (h : hRel k u v) : hSide k u ≠ hSide k v := by
  rcases u with (i | j) | c
  · rcases v with (i' | j') | c'
    · exact (h : False).elim
    · show (false : Bool) ≠ true
      decide
    · cases c'
      · exact (h : False).elim
      · exact (h : False).elim
  · rcases v with (i' | j') | c'
    · exact (h : False).elim
    · exact (h : False).elim
    · cases c'
      · exact (h : False).elim
      · exact (h : False).elim
  · cases c
    · rcases v with (i' | j') | c'
      · show (true : Bool) ≠ false
        decide
      · exact (h : False).elim
      · cases c'
        · exact (h : False).elim
        · exact (h : False).elim
    · rcases v with (i' | j') | c'
      · exact (h : False).elim
      · show (false : Bool) ≠ true
        decide
      · cases c'
        · exact (h : False).elim
        · exact (h : False).elim

theorem hGadget_adj (k : ℕ) (u v : HV k) :
    (HGadget k).Adj u v ↔ (hRel k u v ∨ hRel k v u) := by
  unfold HGadget
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    intro he
    rcases h with h | h
    · exact hRel_side k u v h (by rw [he])
    · exact hRel_side k v u h (by rw [he])

theorem hGadget_noTriangle (k : ℕ) : NoTriangle (HGadget k) :=
  noTriangle_of_coloring (HGadget k) (hSide k) (fun (u v : HV k) h => by
    rcases (hGadget_adj k u v).mp h with h' | h'
    · exact hRel_side k u v h'
    · exact (hRel_side k v u h').symm)

/-- The two ports of `HGadget k` are not adjacent. -/
theorem hGadget_ports (k : ℕ) (x y : HV k) (hx : hPort k x) (hy : hPort k y) :
    ¬ (HGadget k).Adj x y := by
  intro h
  rcases x with x' | c
  · exact (hx : False).elim
  · rcases y with y' | c'
    · exact (hy : False).elim
    · cases c
      · cases c'
        · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
        · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
      · cases c'
        · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
        · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim

/-- For `k ≥ 2`, every index has another index. -/
theorem exists_fin_ne (k : ℕ) (hk : 2 ≤ k) (i : Fin k) : ∃ m : Fin k, m ≠ i := by
  by_cases hi : i.1 = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro he
    have hv : (1 : ℕ) = i.1 := congrArg Fin.val he
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro he
    have hv : (0 : ℕ) = i.1 := congrArg Fin.val he
    omega

/-- `HGadget k` with the ports `a`, `b` is a gadget for `k ≥ 2`; `x₁` and `z₁` dominate it. -/
theorem hGadget_isGadget (k : ℕ) (hk : 2 ≤ k) :
    IsGadget (HGadget k) (hPort k) (Sum.inl (Sum.inl ⟨0, by omega⟩))
      (Sum.inl (Sum.inr ⟨0, by omega⟩)) := by
  have h01 : (0 : ℕ) + 1 < k := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    cases h
  · intro h
    exact (h : False).elim
  · intro q
    rcases q with (i | j) | c
    · by_cases hi : i.1 = 0
      · left
        exact congrArg Sum.inl (congrArg Sum.inl (Fin.ext hi))
      · right
        right
        right
        have hr : hRel k (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr ⟨0, by omega⟩)) :=
          Or.inl (fun he => hi (congrArg Fin.val he))
        exact (hGadget_adj k _ _).mpr (Or.inr hr)
    · by_cases hj : j.1 = 0
      · right
        left
        exact congrArg Sum.inl (congrArg Sum.inr (Fin.ext hj))
      · right
        right
        left
        have hr : hRel k (Sum.inl (Sum.inl ⟨0, by omega⟩)) (Sum.inl (Sum.inr j)) :=
          Or.inl (fun he => hj (congrArg Fin.val he).symm)
        exact (hGadget_adj k _ _).mpr (Or.inl hr)
    · cases c
      · right
        right
        left
        have hr : hRel k (Sum.inr false) (Sum.inl (Sum.inl ⟨0, by omega⟩)) := h01
        exact (hGadget_adj k _ _).mpr (Or.inr hr)
      · right
        right
        right
        have hr : hRel k (Sum.inr true) (Sum.inl (Sum.inr ⟨0, by omega⟩)) := h01
        exact (hGadget_adj k _ _).mpr (Or.inr hr)
  · intro y
    rcases y with (i | j) | c
    · obtain ⟨m, hm⟩ := exists_fin_ne k hk i
      refine ⟨Sum.inl (Sum.inl m), ?_, ?_, ?_⟩
      · intro h
        exact (h : False).elim
      · intro he
        exact hm (Sum.inl.inj (Sum.inl.inj he))
      · intro h
        rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
    · obtain ⟨m, hm⟩ := exists_fin_ne k hk j
      refine ⟨Sum.inl (Sum.inr m), ?_, ?_, ?_⟩
      · intro h
        exact (h : False).elim
      · intro he
        exact hm (Sum.inr.inj (Sum.inl.inj he))
      · intro h
        rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
    · cases c
      · refine ⟨Sum.inl (Sum.inr ⟨0, by omega⟩), ?_, ?_, ?_⟩
        · intro h
          exact (h : False).elim
        · intro he
          cases he
        · intro h
          rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
      · refine ⟨Sum.inl (Sum.inl ⟨0, by omega⟩), ?_, ?_, ?_⟩
        · intro h
          exact (h : False).elim
        · intro he
          cases he
        · intro h
          rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
  · intro p y hp
    rcases p with p' | c
    · exact (hp : False).elim
    · cases c
      · -- the port `a`
        rcases y with (i | j) | c'
        · by_cases hi : i.1 + 1 = k
          · refine ⟨Sum.inr true, ?_, ?_, ?_, ?_⟩
            · intro he
              cases he
            · intro he
              cases he
            · intro h
              rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
            · intro h
              rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
          · refine ⟨Sum.inl (Sum.inl ⟨k - 1, by omega⟩), ?_, ?_, ?_, ?_⟩
            · intro he
              cases he
            · intro he
              have hv : k - 1 = i.1 := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj he))
              omega
            · intro h
              rcases (hGadget_adj k _ _).mp h with h' | h'
              · have h'' : k - 1 + 1 < k := h'
                omega
              · exact (h' : False).elim
            · intro h
              rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
        · obtain ⟨m, hm⟩ := exists_fin_ne k hk j
          refine ⟨Sum.inl (Sum.inr m), ?_, ?_, ?_, ?_⟩
          · intro he
            cases he
          · intro he
            exact hm (Sum.inr.inj (Sum.inl.inj he))
          · intro h
            rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
          · intro h
            rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
        · refine ⟨Sum.inl (Sum.inl ⟨k - 1, by omega⟩), ?_, ?_, ?_, ?_⟩
          · intro he
            cases he
          · intro he
            cases he
          · intro h
            rcases (hGadget_adj k _ _).mp h with h' | h'
            · have h'' : k - 1 + 1 < k := h'
              omega
            · exact (h' : False).elim
          · intro h
            cases c'
            · rcases (hGadget_adj k _ _).mp h with h' | h'
              · have h'' : k - 1 + 1 < k := h'
                omega
              · exact (h' : False).elim
            · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
      · -- the port `b`
        rcases y with (i | j) | c'
        · obtain ⟨m, hm⟩ := exists_fin_ne k hk i
          refine ⟨Sum.inl (Sum.inl m), ?_, ?_, ?_, ?_⟩
          · intro he
            cases he
          · intro he
            exact hm (Sum.inl.inj (Sum.inl.inj he))
          · intro h
            rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
          · intro h
            rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
        · by_cases hj : j.1 + 1 = k
          · refine ⟨Sum.inr false, ?_, ?_, ?_, ?_⟩
            · intro he
              cases he
            · intro he
              cases he
            · intro h
              rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
            · intro h
              rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
          · refine ⟨Sum.inl (Sum.inr ⟨k - 1, by omega⟩), ?_, ?_, ?_, ?_⟩
            · intro he
              cases he
            · intro he
              have hv : k - 1 = j.1 := congrArg Fin.val (Sum.inr.inj (Sum.inl.inj he))
              omega
            · intro h
              rcases (hGadget_adj k _ _).mp h with h' | h'
              · have h'' : k - 1 + 1 < k := h'
                omega
              · exact (h' : False).elim
            · intro h
              rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
        · refine ⟨Sum.inl (Sum.inr ⟨k - 1, by omega⟩), ?_, ?_, ?_, ?_⟩
          · intro he
            cases he
          · intro he
            cases he
          · intro h
            rcases (hGadget_adj k _ _).mp h with h' | h'
            · have h'' : k - 1 + 1 < k := h'
              omega
            · exact (h' : False).elim
          · intro h
            cases c'
            · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
            · rcases (hGadget_adj k _ _).mp h with h' | h'
              · have h'' : k - 1 + 1 < k := h'
                omega
              · exact (h' : False).elim

/-- Every vertex `xᵢ` of `HGadget k` has `k` neighbours. -/
theorem vdeg_hGadget_x (k : ℕ) (i : Fin k) : vdeg (HGadget k) (Sum.inl (Sum.inl i)) = k := by
  have hik := i.2
  by_cases hi : i.1 + 1 = k
  · have hN : ∀ q : HV k,
        q ∈ ((∅ : Finset (Fin k)).disjSum (Finset.univ : Finset (Fin k))).disjSum
          (∅ : Finset Bool) ↔ (HGadget k).Adj (Sum.inl (Sum.inl i)) q := by
      intro q
      rcases q with (i' | j) | c
      · rw [Finset.inl_mem_disjSum, Finset.inl_mem_disjSum]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
      · rw [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
        constructor
        · intro _
          have hr : hRel k (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) := Or.inr hi
          exact (hGadget_adj k _ _).mpr (Or.inl hr)
        · intro _
          exact Finset.mem_univ j
      · rw [Finset.inr_mem_disjSum]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          exfalso
          cases c
          · rcases (hGadget_adj k _ _).mp h with h' | h'
            · exact h'
            · have h'' : i.1 + 1 < k := h'
              omega
          · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact h'
    have h := vdeg_eq_card (HGadget k) (Sum.inl (Sum.inl i)) _ hN
    simp only [Finset.card_disjSum, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at h
    omega
  · have hlt : i.1 + 1 < k := by omega
    have hN : ∀ q : HV k,
        q ∈ ((∅ : Finset (Fin k)).disjSum ((Finset.univ : Finset (Fin k)).erase i)).disjSum
          ({false} : Finset Bool) ↔ (HGadget k).Adj (Sum.inl (Sum.inl i)) q := by
      intro q
      rcases q with (i' | j) | c
      · rw [Finset.inl_mem_disjSum, Finset.inl_mem_disjSum]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
      · rw [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_erase]
        constructor
        · rintro ⟨hne, -⟩
          have hr : hRel k (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) :=
            Or.inl (fun he => hne he.symm)
          exact (hGadget_adj k _ _).mpr (Or.inl hr)
        · intro h
          rcases (hGadget_adj k _ _).mp h with h' | h'
          · rcases (h' : i ≠ j ∨ i.1 + 1 = k) with h1 | h1
            · exact ⟨fun he => h1 he.symm, Finset.mem_univ j⟩
            · exact absurd h1 hi
          · exact (h' : False).elim
      · rw [Finset.inr_mem_disjSum, Finset.mem_singleton]
        constructor
        · intro hc
          rw [hc]
          have hr : hRel k (Sum.inr false) (Sum.inl (Sum.inl i)) := hlt
          exact (hGadget_adj k _ _).mpr (Or.inr hr)
        · intro h
          cases c
          · rfl
          · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
    have h := vdeg_eq_card (HGadget k) (Sum.inl (Sum.inl i)) _ hN
    simp only [Finset.card_disjSum, Finset.card_empty, Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ i)] at h
    omega

/-- Every vertex `zⱼ` of `HGadget k` has `k` neighbours. -/
theorem vdeg_hGadget_z (k : ℕ) (j : Fin k) : vdeg (HGadget k) (Sum.inl (Sum.inr j)) = k := by
  have hjk := j.2
  by_cases hj : j.1 + 1 = k
  · have hN : ∀ q : HV k,
        q ∈ ((Finset.univ : Finset (Fin k)).disjSum (∅ : Finset (Fin k))).disjSum
          (∅ : Finset Bool) ↔ (HGadget k).Adj (Sum.inl (Sum.inr j)) q := by
      intro q
      rcases q with (i | j') | c
      · rw [Finset.inl_mem_disjSum, Finset.inl_mem_disjSum]
        constructor
        · intro _
          have hr : hRel k (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) := by
            by_cases he : i = j
            · right
              rw [he]
              exact hj
            · left
              exact he
          exact (hGadget_adj k _ _).mpr (Or.inr hr)
        · intro _
          exact Finset.mem_univ i
      · rw [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
      · rw [Finset.inr_mem_disjSum]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          exfalso
          cases c
          · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact h'
          · rcases (hGadget_adj k _ _).mp h with h' | h'
            · exact h'
            · have h'' : j.1 + 1 < k := h'
              omega
    have h := vdeg_eq_card (HGadget k) (Sum.inl (Sum.inr j)) _ hN
    simp only [Finset.card_disjSum, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at h
    omega
  · have hlt : j.1 + 1 < k := by omega
    have hN : ∀ q : HV k,
        q ∈ (((Finset.univ : Finset (Fin k)).erase j).disjSum (∅ : Finset (Fin k))).disjSum
          ({true} : Finset Bool) ↔ (HGadget k).Adj (Sum.inl (Sum.inr j)) q := by
      intro q
      rcases q with (i | j') | c
      · rw [Finset.inl_mem_disjSum, Finset.inl_mem_disjSum, Finset.mem_erase]
        constructor
        · rintro ⟨hne, -⟩
          have hr : hRel k (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) := Or.inl hne
          exact (hGadget_adj k _ _).mpr (Or.inr hr)
        · intro h
          rcases (hGadget_adj k _ _).mp h with h' | h'
          · exact (h' : False).elim
          · rcases (h' : i ≠ j ∨ i.1 + 1 = k) with h1 | h1
            · exact ⟨h1, Finset.mem_univ i⟩
            · refine ⟨?_, Finset.mem_univ i⟩
              intro he
              apply hj
              rw [← he]
              exact h1
      · rw [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
      · rw [Finset.inr_mem_disjSum, Finset.mem_singleton]
        constructor
        · intro hc
          rw [hc]
          have hr : hRel k (Sum.inr true) (Sum.inl (Sum.inr j)) := hlt
          exact (hGadget_adj k _ _).mpr (Or.inr hr)
        · intro h
          cases c
          · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
          · rfl
    have h := vdeg_eq_card (HGadget k) (Sum.inl (Sum.inr j)) _ hN
    simp only [Finset.card_disjSum, Finset.card_empty, Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ j)] at h
    omega

/-- Each port of `HGadget k` has `k - 1` neighbours in the gadget. -/
theorem vdeg_hGadget_port (k : ℕ) (hk : 1 ≤ k) (c : Bool) :
    vdeg (HGadget k) (Sum.inr c) = k - 1 := by
  cases c
  · have hN : ∀ q : HV k,
        q ∈ (((Finset.univ : Finset (Fin k)).erase ⟨k - 1, by omega⟩).disjSum
          (∅ : Finset (Fin k))).disjSum (∅ : Finset Bool) ↔
            (HGadget k).Adj (Sum.inr false) q := by
      intro q
      rcases q with (i | j) | c'
      · rw [Finset.inl_mem_disjSum, Finset.inl_mem_disjSum, Finset.mem_erase]
        constructor
        · rintro ⟨hne, -⟩
          have hik := i.2
          have hlt : i.1 + 1 < k := by
            by_contra hc
            apply hne
            apply Fin.ext
            show i.1 = k - 1
            omega
          have hr : hRel k (Sum.inr false) (Sum.inl (Sum.inl i)) := hlt
          exact (hGadget_adj k _ _).mpr (Or.inl hr)
        · intro h
          rcases (hGadget_adj k _ _).mp h with h' | h'
          · have hlt : i.1 + 1 < k := h'
            refine ⟨?_, Finset.mem_univ i⟩
            intro he
            have hv : i.1 = k - 1 := congrArg Fin.val he
            omega
          · exact (h' : False).elim
      · rw [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
      · rw [Finset.inr_mem_disjSum]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          exfalso
          cases c'
          · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact h'
          · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact h'
    have h := vdeg_eq_card (HGadget k) (Sum.inr false) _ hN
    simp only [Finset.card_disjSum, Finset.card_empty, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))] at h
    omega
  · have hN : ∀ q : HV k,
        q ∈ ((∅ : Finset (Fin k)).disjSum
          ((Finset.univ : Finset (Fin k)).erase ⟨k - 1, by omega⟩)).disjSum (∅ : Finset Bool) ↔
            (HGadget k).Adj (Sum.inr true) q := by
      intro q
      rcases q with (i | j) | c'
      · rw [Finset.inl_mem_disjSum, Finset.inl_mem_disjSum]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact (h' : False).elim
      · rw [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_erase]
        constructor
        · rintro ⟨hne, -⟩
          have hjk := j.2
          have hlt : j.1 + 1 < k := by
            by_contra hc
            apply hne
            apply Fin.ext
            show j.1 = k - 1
            omega
          have hr : hRel k (Sum.inr true) (Sum.inl (Sum.inr j)) := hlt
          exact (hGadget_adj k _ _).mpr (Or.inl hr)
        · intro h
          rcases (hGadget_adj k _ _).mp h with h' | h'
          · have hlt : j.1 + 1 < k := h'
            refine ⟨?_, Finset.mem_univ j⟩
            intro he
            have hv : j.1 = k - 1 := congrArg Fin.val he
            omega
          · exact (h' : False).elim
      · rw [Finset.inr_mem_disjSum]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          exfalso
          cases c'
          · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact h'
          · rcases (hGadget_adj k _ _).mp h with h' | h' <;> exact h'
    have h := vdeg_eq_card (HGadget k) (Sum.inr true) _ hN
    simp only [Finset.card_disjSum, Finset.card_empty, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))] at h
    omega

/-! ## The reduction -/

/-- The vertices with an even number of neighbours: each receives one copy of `TGadget`. -/
abbrev ParityIdx {V : Type*} [Fintype V] (G : SimpleGraph V) : Type _ :=
  {v : V // vdeg G v % 2 = 0}

/-- One copy of `TGadget` is attached to every vertex with an even number of neighbours. -/
noncomputable def parityFix {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph (V ⊕ (ParityIdx G × Fin 7)) :=
  attach G TGadget (fun (q : Fin 7) => q = 0) (fun (i : ParityIdx G) => i.1)

/-- For odd `k ≥ 3`, if every vertex of `G` has at most `k` neighbours, then every vertex of
`parityFix G` has an odd number of neighbours, at most `k`. -/
theorem vdeg_parityFix {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk3 : 3 ≤ k)
    (hodd : k % 2 = 1) (hle : ∀ v : V, vdeg G v ≤ k) (q : V ⊕ (ParityIdx G × Fin 7)) :
    vdeg (parityFix G) q % 2 = 1 ∧ vdeg (parityFix G) q ≤ k := by
  rcases q with u | ⟨i, x⟩
  · have hle' := hle u
    by_cases hu : vdeg G u % 2 = 0
    · have h : vdeg (parityFix G) (Sum.inl u) =
          vdeg G u + ({⟨u, hu⟩} : Finset (ParityIdx G)).card * ({0} : Finset (Fin 7)).card :=
        vdeg_attach_inl G TGadget (fun (q : Fin 7) => q = 0) (fun (i : ParityIdx G) => i.1) u
          {⟨u, hu⟩}
          (fun (i : ParityIdx G) => ⟨fun hi => congrArg Subtype.val (Finset.mem_singleton.mp hi),
            fun hi => Finset.mem_singleton.mpr (Subtype.ext hi)⟩)
          {0} (fun (x : Fin 7) => Finset.mem_singleton)
      rw [Finset.card_singleton, Finset.card_singleton] at h
      constructor <;> omega
    · have h : vdeg (parityFix G) (Sum.inl u) =
          vdeg G u + (∅ : Finset (ParityIdx G)).card * ({0} : Finset (Fin 7)).card :=
        vdeg_attach_inl G TGadget (fun (q : Fin 7) => q = 0) (fun (i : ParityIdx G) => i.1) u
          ∅
          (fun (i : ParityIdx G) => ⟨fun hi => absurd hi (by simp), fun hi => by
            exfalso
            have h2 : vdeg G i.1 % 2 = 0 := i.2
            have hi' : i.1 = u := hi
            rw [hi'] at h2
            exact hu h2⟩)
          {0} (fun (x : Fin 7) => Finset.mem_singleton)
      rw [Finset.card_empty, Finset.card_singleton] at h
      constructor <;> omega
  · by_cases hx : x = 0
    · have h : vdeg (parityFix G) (Sum.inr (i, x)) =
          ({i.1} : Finset V).card + vdeg TGadget x :=
        vdeg_attach_inr G TGadget (fun (q : Fin 7) => q = 0) (fun (i : ParityIdx G) => i.1) i x
          {i.1}
          (fun (v : V) => ⟨fun hv => ⟨(Finset.mem_singleton.mp hv).symm, hx⟩,
            fun hv => Finset.mem_singleton.mpr hv.1.symm⟩)
      rw [Finset.card_singleton, hx, vdeg_tGadget_zero] at h
      rw [hx]
      constructor <;> omega
    · have h : vdeg (parityFix G) (Sum.inr (i, x)) =
          (∅ : Finset V).card + vdeg TGadget x :=
        vdeg_attach_inr G TGadget (fun (q : Fin 7) => q = 0) (fun (i : ParityIdx G) => i.1) i x
          ∅
          (fun (v : V) => ⟨fun hv => absurd hv (by simp), fun hv => absurd hv.2 hx⟩)
      rw [Finset.card_empty, vdeg_tGadget_ne x hx] at h
      constructor <;> omega

theorem parityFix_noTriangle {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : NoTriangle G) :
    NoTriangle (parityFix G) :=
  attach_noTriangle G TGadget (fun (q : Fin 7) => q = 0) (fun (i : ParityIdx G) => i.1) hG
    tGadget_noTriangle (fun (x y : Fin 7) hx hy => tGadget_ports x y hx hy)

/-- The copies of `HGadget k`: `(k - deg v) / 2` copies for every vertex `v`. -/
abbrev PadIdx {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V) : Type _ :=
  Σ v : V, Fin ((k - vdeg G v) / 2)

/-- `(k - deg v) / 2` copies of `HGadget k` are attached to every vertex `v`. -/
noncomputable def regularize {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V) :
    SimpleGraph (V ⊕ (PadIdx k G × HV k)) :=
  attach G (HGadget k) (hPort k) (fun (s : PadIdx k G) => s.1)

/-- If every vertex of `G` has at most `k` neighbours and their number has the parity of `k`,
then `regularize k G` is `k`-regular (`k ≥ 2`). -/
theorem vdeg_regularize {V : Type*} [Fintype V] (k : ℕ) (hk : 2 ≤ k) (G : SimpleGraph V)
    (hpar : ∀ v : V, vdeg G v % 2 = k % 2) (hle : ∀ v : V, vdeg G v ≤ k)
    (q : V ⊕ (PadIdx k G × HV k)) : vdeg (regularize k G) q = k := by
  classical
  rcases q with u | ⟨s, x⟩
  · have hF : ∀ s : PadIdx k G,
        s ∈ (Finset.univ : Finset (Fin ((k - vdeg G u) / 2))).image
          (fun (j : Fin ((k - vdeg G u) / 2)) => (⟨u, j⟩ : PadIdx k G)) ↔ s.1 = u := by
      intro s
      constructor
      · intro h
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
        rfl
      · rcases s with ⟨v, j⟩
        intro h
        have h' : v = u := h
        subst h'
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hinj : Function.Injective
        (fun (j : Fin ((k - vdeg G u) / 2)) => (⟨u, j⟩ : PadIdx k G)) := by
      intro a b hab
      first
        | exact sigma_mk_injective hab
        | exact eq_of_heq (Sigma.mk.inj hab).2
    have hFc : ((Finset.univ : Finset (Fin ((k - vdeg G u) / 2))).image
        (fun (j : Fin ((k - vdeg G u) / 2)) => (⟨u, j⟩ : PadIdx k G))).card =
          (k - vdeg G u) / 2 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hPf : ∀ x : HV k,
        x ∈ (∅ : Finset (Fin k ⊕ Fin k)).disjSum (Finset.univ : Finset Bool) ↔ hPort k x := by
      intro x
      rcases x with y | c
      · rw [Finset.inl_mem_disjSum]
        exact ⟨fun h => absurd h (by simp), fun h => (h : False).elim⟩
      · rw [Finset.inr_mem_disjSum]
        exact ⟨fun _ => trivial, fun _ => Finset.mem_univ c⟩
    have h : vdeg (regularize k G) (Sum.inl u) = vdeg G u +
        ((Finset.univ : Finset (Fin ((k - vdeg G u) / 2))).image
          (fun (j : Fin ((k - vdeg G u) / 2)) => (⟨u, j⟩ : PadIdx k G))).card *
          ((∅ : Finset (Fin k ⊕ Fin k)).disjSum (Finset.univ : Finset Bool)).card :=
      vdeg_attach_inl G (HGadget k) (hPort k) (fun (s : PadIdx k G) => s.1) u _ hF _ hPf
    rw [hFc, Finset.card_disjSum, Finset.card_empty, Finset.card_univ, Fintype.card_bool] at h
    have h1 := hpar u
    have h2 := hle u
    omega
  · rcases x with (i | j) | c
    · have h : vdeg (regularize k G) (Sum.inr (s, Sum.inl (Sum.inl i))) =
          (∅ : Finset V).card + vdeg (HGadget k) (Sum.inl (Sum.inl i)) :=
        vdeg_attach_inr G (HGadget k) (hPort k) (fun (s : PadIdx k G) => s.1) s
          (Sum.inl (Sum.inl i)) ∅
          (fun (v : V) => ⟨fun hv => absurd hv (by simp), fun hv => (hv.2 : False).elim⟩)
      rw [Finset.card_empty, vdeg_hGadget_x k i] at h
      omega
    · have h : vdeg (regularize k G) (Sum.inr (s, Sum.inl (Sum.inr j))) =
          (∅ : Finset V).card + vdeg (HGadget k) (Sum.inl (Sum.inr j)) :=
        vdeg_attach_inr G (HGadget k) (hPort k) (fun (s : PadIdx k G) => s.1) s
          (Sum.inl (Sum.inr j)) ∅
          (fun (v : V) => ⟨fun hv => absurd hv (by simp), fun hv => (hv.2 : False).elim⟩)
      rw [Finset.card_empty, vdeg_hGadget_z k j] at h
      omega
    · have h : vdeg (regularize k G) (Sum.inr (s, Sum.inr c)) =
          ({s.1} : Finset V).card + vdeg (HGadget k) (Sum.inr c) :=
        vdeg_attach_inr G (HGadget k) (hPort k) (fun (s : PadIdx k G) => s.1) s
          (Sum.inr c) {s.1}
          (fun (v : V) => ⟨fun hv => ⟨(Finset.mem_singleton.mp hv).symm, trivial⟩,
            fun hv => Finset.mem_singleton.mpr hv.1.symm⟩)
      rw [Finset.card_singleton, vdeg_hGadget_port k (by omega) c] at h
      omega

theorem regularize_noTriangle {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V)
    (hG : NoTriangle G) : NoTriangle (regularize k G) :=
  attach_noTriangle G (HGadget k) (hPort k) (fun (s : PadIdx k G) => s.1) hG
    (hGadget_noTriangle k) (hGadget_ports k)

/-- For odd `k ≥ 3`, if every vertex of `G` has at most `k` neighbours, the graph
`regularize k (parityFix G)` is `k`-regular. -/
theorem oddRegular_regular {V : Type*} [Fintype V] (k : ℕ) (hk3 : 3 ≤ k) (hodd : k % 2 = 1)
    (G : SimpleGraph V) (hle : ∀ v : V, vdeg G v ≤ k)
    (q : (V ⊕ (ParityIdx G × Fin 7)) ⊕ (PadIdx k (parityFix G) × HV k)) :
    vdeg (regularize k (parityFix G)) q = k :=
  vdeg_regularize k (by omega) (parityFix G)
    (fun (v : V ⊕ (ParityIdx G × Fin 7)) => by
      have h := (vdeg_parityFix G k hk3 hodd hle v).1
      omega)
    (fun (v : V ⊕ (ParityIdx G × Fin 7)) => (vdeg_parityFix G k hk3 hodd hle v).2) q

/-- If `G` has no triangle, the graph `regularize k (parityFix G)` has no triangle. -/
theorem oddRegular_noTriangle {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V)
    (hG : NoTriangle G) : NoTriangle (regularize k (parityFix G)) :=
  regularize_noTriangle k (parityFix G) (parityFix_noTriangle G hG)

/-- For `k ≥ 2`, `γ(G) ≤ b` exactly when the domination number of `regularize k (parityFix G)`
is at most `b` plus twice the number of attached gadgets. -/
theorem oddRegular_yes_iff {V : Type*} [Fintype V] (k : ℕ) (hk : 2 ≤ k) (G : SimpleGraph V)
    (b : ℕ) :
    (∃ D : Finset ((V ⊕ (ParityIdx G × Fin 7)) ⊕ (PadIdx k (parityFix G) × HV k)),
        IsDominating (regularize k (parityFix G)) D ∧
          D.card ≤ b + 2 * Fintype.card (ParityIdx G) +
            2 * Fintype.card (PadIdx k (parityFix G))) ↔
      ∃ B : Finset V, IsDominating G B ∧ B.card ≤ b := by
  have e1 := attach_yes_iff (parityFix G) (HGadget k) (hPort k)
    (fun (s : PadIdx k (parityFix G)) => s.1) _ _ (hGadget_isGadget k hk)
    (b + 2 * Fintype.card (ParityIdx G))
  have e2 := attach_yes_iff G TGadget (fun (q : Fin 7) => q = 0)
    (fun (i : ParityIdx G) => i.1) 1 2 tGadget_isGadget b
  exact e1.trans e2

/-- The reduction for odd `k ≥ 3`. Let `G` be a triangle-free graph in which every vertex has at
most `k` neighbours. Then `regularize k (parityFix G)` is `k`-regular and triangle-free, and for
every `b`, `γ(G) ≤ b` exactly when its domination number is at most `b` plus twice the number of
attached gadgets. -/
theorem oddRegular_reduction {V : Type*} [Fintype V] (k : ℕ) (hk3 : 3 ≤ k) (hodd : k % 2 = 1)
    (G : SimpleGraph V) (hG : NoTriangle G) (hle : ∀ v : V, vdeg G v ≤ k) :
    (∀ q : (V ⊕ (ParityIdx G × Fin 7)) ⊕ (PadIdx k (parityFix G) × HV k),
        vdeg (regularize k (parityFix G)) q = k) ∧
      NoTriangle (regularize k (parityFix G)) ∧
      ∀ b : ℕ,
        (∃ D : Finset ((V ⊕ (ParityIdx G × Fin 7)) ⊕ (PadIdx k (parityFix G) × HV k)),
          IsDominating (regularize k (parityFix G)) D ∧
            D.card ≤ b + 2 * Fintype.card (ParityIdx G) +
              2 * Fintype.card (PadIdx k (parityFix G))) ↔
          ∃ B : Finset V, IsDominating G B ∧ B.card ≤ b :=
  ⟨oddRegular_regular k hk3 hodd G hle, oddRegular_noTriangle k G hG,
    fun (b : ℕ) => oddRegular_yes_iff k (by omega) G b⟩

/-! ## Removing the triangles: six subdivision vertices on every edge -/

/-- An upper bound for the number of neighbours: any finite set that contains them. -/
theorem vdeg_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (N : Finset V)
    (hN : ∀ u : V, G.Adj v u → u ∈ N) : vdeg G v ≤ N.card := by
  obtain ⟨M, hM, hc⟩ := vdeg_spec G v
  rw [← hc]
  exact Finset.card_le_card (fun (u : V) hu => hN u ((hM u).mp hu))

/-- The ordered pairs of adjacent vertices (two for every edge). -/
abbrev DartOf {V : Type*} (G : SimpleGraph V) : Type _ := {p : V × V // G.Adj p.1 p.2}

/-- The reversed pair. -/
def dartSwap {V : Type*} (G : SimpleGraph V) (d : DartOf G) : DartOf G :=
  ⟨(d.1.2, d.1.1), d.2.symm⟩

theorem dartOf_ne_swap {V : Type*} (G : SimpleGraph V) (d : DartOf G)
    (h : d.1 = (d.1.2, d.1.1)) : False :=
  G.ne_of_adj d.2 (congrArg Prod.fst h)

/-- The relation behind `subdivide`. -/
def subRel {V : Type*} (G : SimpleGraph V) :
    V ⊕ (DartOf G × Fin 3) → V ⊕ (DartOf G × Fin 3) → Prop
  | Sum.inl _, Sum.inl _ => False
  | Sum.inl u, Sum.inr (d, j) => j.1 = 0 ∧ d.1.1 = u
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr (d, i), Sum.inr (e, j) =>
      (d = e ∧ i.1 + 1 = j.1) ∨ (i.1 = 2 ∧ j.1 = 2 ∧ e.1 = (d.1.2, d.1.1))

/-- Every edge `uv` of `G` is replaced by the path
`u, ((u,v),0), ((u,v),1), ((u,v),2), ((v,u),2), ((v,u),1), ((v,u),0), v`. -/
def subdivide {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ (DartOf G × Fin 3)) :=
  SimpleGraph.fromRel (subRel G)

theorem sub_not_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    ¬ (subdivide G).Adj (Sum.inl u) (Sum.inl v) := by
  unfold subdivide
  rw [SimpleGraph.fromRel_adj]
  rintro ⟨-, h | h⟩
  · exact h
  · exact h

theorem sub_adj_inl_inr {V : Type*} (G : SimpleGraph V) (u : V) (d : DartOf G) (j : Fin 3) :
    (subdivide G).Adj (Sum.inl u) (Sum.inr (d, j)) ↔ (j.1 = 0 ∧ d.1.1 = u) := by
  unfold subdivide
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact (h : False).elim
  · intro h
    exact ⟨fun he => by cases he, Or.inl h⟩

theorem sub_adj_inr_inl {V : Type*} (G : SimpleGraph V) (d : DartOf G) (j : Fin 3) (u : V) :
    (subdivide G).Adj (Sum.inr (d, j)) (Sum.inl u) ↔ (j.1 = 0 ∧ d.1.1 = u) :=
  (SimpleGraph.adj_comm _ _ _).trans (sub_adj_inl_inr G u d j)

theorem sub_adj_inr_inr {V : Type*} (G : SimpleGraph V) (d : DartOf G) (i : Fin 3)
    (e : DartOf G) (j : Fin 3) :
    (subdivide G).Adj (Sum.inr (d, i)) (Sum.inr (e, j)) ↔
      ((d = e ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
        (i.1 = 2 ∧ j.1 = 2 ∧ e.1 = (d.1.2, d.1.1))) := by
  unfold subdivide
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · have h' : (d = e ∧ i.1 + 1 = j.1) ∨ (i.1 = 2 ∧ j.1 = 2 ∧ e.1 = (d.1.2, d.1.1)) := h
      rcases h' with ⟨h1, h2⟩ | h3
      · exact Or.inl ⟨h1, Or.inl h2⟩
      · exact Or.inr h3
    · have h' : (e = d ∧ j.1 + 1 = i.1) ∨ (j.1 = 2 ∧ i.1 = 2 ∧ d.1 = (e.1.2, e.1.1)) := h
      rcases h' with ⟨h1, h2⟩ | ⟨h3, h4, h5⟩
      · exact Or.inl ⟨h1.symm, Or.inr h2⟩
      · have a1 : d.1.1 = e.1.2 := congrArg Prod.fst h5
        have a2 : d.1.2 = e.1.1 := congrArg Prod.snd h5
        exact Or.inr ⟨h4, h3, Prod.ext a2.symm a1.symm⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro he
      have hp : (d, i) = (e, j) := Sum.inr.inj he
      have hd : d = e := (Prod.mk.inj hp).1
      have hi : i = j := (Prod.mk.inj hp).2
      rcases h with ⟨-, h2⟩ | ⟨-, -, h5⟩
      · rw [hi] at h2
        omega
      · rw [hd] at h5
        exact dartOf_ne_swap G e h5
    · rcases h with ⟨h1, h2 | h2⟩ | h3
      · have hr : subRel G (Sum.inr (d, i)) (Sum.inr (e, j)) := Or.inl ⟨h1, h2⟩
        exact Or.inl hr
      · have hr : subRel G (Sum.inr (e, j)) (Sum.inr (d, i)) := Or.inl ⟨h1.symm, h2⟩
        exact Or.inr hr
      · have hr : subRel G (Sum.inr (d, i)) (Sum.inr (e, j)) := Or.inr h3
        exact Or.inl hr

/-- The subdivided graph has no triangle. -/
theorem subdivide_noTriangle {V : Type*} (G : SimpleGraph V) : NoTriangle (subdivide G) := by
  intro a b c hab hbc hac
  rcases a with u | ⟨d1, i1⟩
  · rcases b with v | ⟨d2, i2⟩
    · exact sub_not_adj_inl_inl G u v hab
    · rcases c with t | ⟨d3, i3⟩
      · exact sub_not_adj_inl_inl G u t hac
      · have h1 := (sub_adj_inl_inr G u d2 i2).mp hab
        have h2 := (sub_adj_inl_inr G u d3 i3).mp hac
        rcases (sub_adj_inr_inr G d2 i2 d3 i3).mp hbc with ⟨-, h3⟩ | ⟨h3, -, -⟩
        · omega
        · omega
  · rcases b with v | ⟨d2, i2⟩
    · rcases c with t | ⟨d3, i3⟩
      · exact sub_not_adj_inl_inl G v t hbc
      · have h1 := (sub_adj_inr_inl G d1 i1 v).mp hab
        have h2 := (sub_adj_inl_inr G v d3 i3).mp hbc
        rcases (sub_adj_inr_inr G d1 i1 d3 i3).mp hac with ⟨-, h3⟩ | ⟨h3, -, -⟩
        · omega
        · omega
    · rcases c with t | ⟨d3, i3⟩
      · have h1 := (sub_adj_inr_inl G d1 i1 t).mp hac
        have h2 := (sub_adj_inr_inl G d2 i2 t).mp hbc
        rcases (sub_adj_inr_inr G d1 i1 d2 i2).mp hab with ⟨-, h3⟩ | ⟨h3, -, -⟩
        · omega
        · omega
      · rcases (sub_adj_inr_inr G d1 i1 d2 i2).mp hab with ⟨e12, a12⟩ | ⟨p1, p2, s12⟩
        · rcases (sub_adj_inr_inr G d2 i2 d3 i3).mp hbc with ⟨e23, a23⟩ | ⟨q2, q3, s23⟩
          · rcases (sub_adj_inr_inr G d1 i1 d3 i3).mp hac with ⟨e13, a13⟩ | ⟨r1, r3, s13⟩
            · omega
            · rw [← e23, ← e12] at s13
              exact dartOf_ne_swap G d1 s13
          · rcases (sub_adj_inr_inr G d1 i1 d3 i3).mp hac with ⟨e13, a13⟩ | ⟨r1, r3, s13⟩
            · rw [← e13, ← e12] at s23
              exact dartOf_ne_swap G d1 s23
            · omega
        · rcases (sub_adj_inr_inr G d2 i2 d3 i3).mp hbc with ⟨e23, a23⟩ | ⟨q2, q3, s23⟩
          · rcases (sub_adj_inr_inr G d1 i1 d3 i3).mp hac with ⟨e13, a13⟩ | ⟨r1, r3, s13⟩
            · rw [e13, ← e23] at s12
              exact dartOf_ne_swap G d2 s12
            · omega
          · rcases (sub_adj_inr_inr G d1 i1 d3 i3).mp hac with ⟨e13, a13⟩ | ⟨r1, r3, s13⟩
            · omega
            · have a := congrArg Prod.fst s12
              have b' := congrArg Prod.snd s23
              have c' := congrArg Prod.snd s13
              have a1 : d2.1.1 = d1.1.2 := a
              have b1 : d3.1.2 = d2.1.1 := b'
              have c1 : d3.1.2 = d1.1.1 := c'
              exact G.ne_of_adj d1.2 (c1.symm.trans (b1.trans a1))

/-- A vertex of `G` has at most as many neighbours in the subdivided graph as in `G`. -/
theorem vdeg_subdivide_inl {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype (DartOf G)]
    (u : V) : vdeg (subdivide G) (Sum.inl u) ≤ vdeg G u := by
  classical
  obtain ⟨N, hN, hc⟩ := vdeg_spec G u
  have h1 : vdeg (subdivide G) (Sum.inl u) ≤
      ((Finset.univ.filter (fun (d : DartOf G) => d.1.1 = u)).image
        (fun (d : DartOf G) => (Sum.inr (d, 0) : V ⊕ (DartOf G × Fin 3)))).card := by
    apply vdeg_le_card
    intro q hq
    rcases q with v | ⟨d, j⟩
    · exact absurd hq (sub_not_adj_inl_inl G u v)
    · obtain ⟨hj, hd⟩ := (sub_adj_inl_inr G u d j).mp hq
      have hj' : j = 0 := Fin.ext hj
      rw [hj']
      exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩, rfl⟩
  have h2 : (Finset.univ.filter (fun (d : DartOf G) => d.1.1 = u)).card ≤ N.card := by
    apply Finset.card_le_card_of_injOn (fun (d : DartOf G) => d.1.2)
    · intro d hd
      have hd' : d.1.1 = u := (Finset.mem_filter.mp hd).2
      have hadj : G.Adj u d.1.2 := by
        rw [← hd']
        exact d.2
      exact (hN d.1.2).mpr hadj
    · intro a ha b hb hab
      have ha' : a.1.1 = u := (Finset.mem_filter.mp ha).2
      have hb' : b.1.1 = u := (Finset.mem_filter.mp hb).2
      have hab' : a.1.2 = b.1.2 := hab
      exact Subtype.ext (Prod.ext (ha'.trans hb'.symm) hab')
  rw [← hc]
  exact le_trans h1 (le_trans Finset.card_image_le h2)

/-- Every subdivision vertex has at most two neighbours. -/
theorem vdeg_subdivide_inr {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype (DartOf G)]
    (d : DartOf G) (j : Fin 3) : vdeg (subdivide G) (Sum.inr (d, j)) ≤ 2 := by
  classical
  have hj := j.2
  have hcases : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · refine le_trans (vdeg_le_card (subdivide G) (Sum.inr (d, j))
      ({Sum.inl d.1.1, Sum.inr (d, 1)} : Finset (V ⊕ (DartOf G × Fin 3))) ?_) Finset.card_le_two
    intro q hq
    rcases q with u | ⟨e, i⟩
    · obtain ⟨-, hu⟩ := (sub_adj_inr_inl G d j u).mp hq
      rw [← hu]
      exact Finset.mem_insert_self _ _
    · have hi3 := i.2
      rcases (sub_adj_inr_inr G d j e i).mp hq with ⟨hde, hij⟩ | ⟨hj2, -, -⟩
      · have hi : i = 1 := Fin.ext (by show i.1 = 1; omega)
        rw [← hde, hi]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · omega
  · refine le_trans (vdeg_le_card (subdivide G) (Sum.inr (d, j))
      ({Sum.inr (d, 0), Sum.inr (d, 2)} : Finset (V ⊕ (DartOf G × Fin 3))) ?_) Finset.card_le_two
    intro q hq
    rcases q with u | ⟨e, i⟩
    · obtain ⟨hj0, -⟩ := (sub_adj_inr_inl G d j u).mp hq
      omega
    · have hi3 := i.2
      rcases (sub_adj_inr_inr G d j e i).mp hq with ⟨hde, hij⟩ | ⟨hj2, -, -⟩
      · have hi02 : i.1 = 0 ∨ i.1 = 2 := by omega
        rcases hi02 with hi0 | hi2
        · have hi : i = 0 := Fin.ext (by show i.1 = 0; omega)
          rw [← hde, hi]
          exact Finset.mem_insert_self _ _
        · have hi : i = 2 := Fin.ext (by show i.1 = 2; omega)
          rw [← hde, hi]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · omega
  · refine le_trans (vdeg_le_card (subdivide G) (Sum.inr (d, j))
      ({Sum.inr (d, 1), Sum.inr (dartSwap G d, 2)} : Finset (V ⊕ (DartOf G × Fin 3))) ?_)
      Finset.card_le_two
    intro q hq
    rcases q with u | ⟨e, i⟩
    · obtain ⟨hj0, -⟩ := (sub_adj_inr_inl G d j u).mp hq
      omega
    · have hi3 := i.2
      rcases (sub_adj_inr_inr G d j e i).mp hq with ⟨hde, hij⟩ | ⟨-, hi2, hsw⟩
      · have hi : i = 1 := Fin.ext (by show i.1 = 1; omega)
        rw [← hde, hi]
        exact Finset.mem_insert_self _ _
      · have hi : i = 2 := Fin.ext (by show i.1 = 2; omega)
        have he : e = dartSwap G d := Subtype.ext hsw
        rw [he, hi]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- A dominating set of `G` and one subdivision vertex for every ordered pair of adjacent
vertices dominate the subdivided graph. For the pair `(u, v)` the chosen vertex is the one of
index 1 when `u`, `v` are both inside or both outside the set, of index 2 when only `u` is inside
and of index 0 when only `v` is inside. -/
theorem subdivide_upper {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype (DartOf G)]
    (B : Finset V) (hB : IsDominating G B) :
    ∃ D : Finset (V ⊕ (DartOf G × Fin 3)), IsDominating (subdivide G) D ∧
      D.card ≤ B.card + Fintype.card (DartOf G) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : DartOf G → Fin 3, ∀ d : DartOf G,
      (d.1.1 ∈ B ∧ d.1.2 ∈ B ∧ f d = 1) ∨ (d.1.1 ∈ B ∧ d.1.2 ∉ B ∧ f d = 2) ∨
        (d.1.1 ∉ B ∧ d.1.2 ∈ B ∧ f d = 0) ∨ (d.1.1 ∉ B ∧ d.1.2 ∉ B ∧ f d = 1) := by
    refine ⟨fun (d : DartOf G) =>
      if d.1.1 ∈ B then (if d.1.2 ∈ B then 1 else 2) else (if d.1.2 ∈ B then 0 else 1),
      fun (d : DartOf G) => ?_⟩
    by_cases h1 : d.1.1 ∈ B <;> by_cases h2 : d.1.2 ∈ B <;> simp [h1, h2]
  have v0 : ((0 : Fin 3)).1 = 0 := rfl
  have v1 : ((1 : Fin 3)).1 = 1 := rfl
  have v2 : ((2 : Fin 3)).1 = 2 := rfl
  have hmem : ∀ e : DartOf G, (Sum.inr (e, f e) : V ⊕ (DartOf G × Fin 3)) ∈
      B.disjSum ((Finset.univ : Finset (DartOf G)).image (fun (d : DartOf G) => (d, f d))) :=
    fun (e : DartOf G) => Finset.inr_mem_disjSum.mpr
      (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩)
  refine ⟨B.disjSum ((Finset.univ : Finset (DartOf G)).image (fun (d : DartOf G) => (d, f d))),
    ?_, ?_⟩
  · intro q
    rcases q with u | ⟨d, j⟩
    · rcases hB u with h | ⟨w, hw, hadj⟩
      · exact Or.inl (Finset.inl_mem_disjSum.mpr h)
      · by_cases hu : u ∈ B
        · exact Or.inl (Finset.inl_mem_disjSum.mpr hu)
        · have hfe : f (⟨(u, w), hadj.symm⟩ : DartOf G) = 0 := by
            rcases hf (⟨(u, w), hadj.symm⟩ : DartOf G) with ⟨a, -, -⟩ | ⟨a, -, -⟩ | ⟨-, -, c⟩ |
              ⟨-, b, -⟩
            · exact absurd a hu
            · exact absurd a hu
            · exact c
            · exact absurd hw b
          refine Or.inr ⟨Sum.inr ((⟨(u, w), hadj.symm⟩ : DartOf G),
            f (⟨(u, w), hadj.symm⟩ : DartOf G)), hmem _, ?_⟩
          exact (sub_adj_inr_inl G _ _ u).mpr ⟨(congrArg Fin.val hfe).trans v0, rfl⟩
    · have hj := j.2
      have hfd3 := (f d).2
      by_cases hA : f d = j
      · left
        rw [← hA]
        exact hmem d
      · by_cases hB1 : (f d).1 + 1 = j.1
        · exact Or.inr ⟨Sum.inr (d, f d), hmem d,
            (sub_adj_inr_inr G d (f d) d j).mpr (Or.inl ⟨rfl, Or.inl hB1⟩)⟩
        · by_cases hB2 : j.1 + 1 = (f d).1
          · exact Or.inr ⟨Sum.inr (d, f d), hmem d,
              (sub_adj_inr_inr G d (f d) d j).mpr (Or.inl ⟨rfl, Or.inr hB2⟩)⟩
          · have hne : (f d).1 ≠ j.1 := fun h => hA (Fin.ext h)
            rcases hf d with ⟨-, -, c⟩ | ⟨a, -, c⟩ | ⟨a, b, c⟩ | ⟨-, -, c⟩
            · have hv : (f d).1 = 1 := (congrArg Fin.val c).trans v1
              exfalso
              omega
            · have hv : (f d).1 = 2 := (congrArg Fin.val c).trans v2
              have hj0 : j.1 = 0 := by omega
              exact Or.inr ⟨Sum.inl d.1.1, Finset.inl_mem_disjSum.mpr a,
                (sub_adj_inl_inr G d.1.1 d j).mpr ⟨hj0, rfl⟩⟩
            · have hv : (f d).1 = 0 := (congrArg Fin.val c).trans v0
              have hj2 : j.1 = 2 := by omega
              have hfe : f (dartSwap G d) = 2 := by
                rcases hf (dartSwap G d) with ⟨-, b', -⟩ | ⟨-, -, c'⟩ | ⟨a', -, -⟩ | ⟨a', -, -⟩
                · exact absurd b' a
                · exact c'
                · exact absurd b a'
                · exact absurd b a'
              have hv2 : (f (dartSwap G d)).1 = 2 := (congrArg Fin.val hfe).trans v2
              exact Or.inr ⟨Sum.inr (dartSwap G d, f (dartSwap G d)), hmem (dartSwap G d),
                (sub_adj_inr_inr G (dartSwap G d) (f (dartSwap G d)) d j).mpr
                  (Or.inr ⟨hv2, hj2, rfl⟩)⟩
            · have hv : (f d).1 = 1 := (congrArg Fin.val c).trans v1
              exfalso
              omega
  · rw [Finset.card_disjSum]
    exact Nat.add_le_add_left (le_trans Finset.card_image_le (le_of_eq Finset.card_univ)) _

/-- From a dominating set `D` of the subdivided graph, a dominating set of `G` with at least
`|DartOf G|` fewer vertices: the vertices of `D` in `G`, plus `u` for every ordered pair `(u, v)`
whose three subdivision vertices contain at least two vertices of `D`. -/
theorem subdivide_lower {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype (DartOf G)]
    (D : Finset (V ⊕ (DartOf G × Fin 3))) (hD : IsDominating (subdivide G) D) :
    ∃ B : Finset V, IsDominating G B ∧ B.card + Fintype.card (DartOf G) ≤ D.card := by
  classical
  have v0 : ((0 : Fin 3)).1 = 0 := rfl
  have v1 : ((1 : Fin 3)).1 = 1 := rfl
  have v2 : ((2 : Fin 3)).1 = 2 := rfl
  have hdom : ∀ (d : DartOf G) (j : Fin 3),
      (Sum.inr (d, j) : V ⊕ (DartOf G × Fin 3)) ∈ D ∨
        (j.1 = 0 ∧ (Sum.inl d.1.1 : V ⊕ (DartOf G × Fin 3)) ∈ D) ∨
        (∃ i : Fin 3, (Sum.inr (d, i) : V ⊕ (DartOf G × Fin 3)) ∈ D ∧
          (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
        (j.1 = 2 ∧ ∃ e : DartOf G, ∃ i : Fin 3,
          (Sum.inr (e, i) : V ⊕ (DartOf G × Fin 3)) ∈ D ∧ i.1 = 2 ∧ d.1 = (e.1.2, e.1.1)) := by
    intro d j
    rcases hD (Sum.inr (d, j)) with h | ⟨q, hq, hadj⟩
    · exact Or.inl h
    · rcases q with u | ⟨e, i⟩
      · obtain ⟨h0, hu⟩ := (sub_adj_inl_inr G u d j).mp hadj
        rw [← hu] at hq
        exact Or.inr (Or.inl ⟨h0, hq⟩)
      · rcases (sub_adj_inr_inr G e i d j).mp hadj with ⟨hed, hij⟩ | ⟨hi, hj, hsw⟩
        · rw [hed] at hq
          exact Or.inr (Or.inr (Or.inl ⟨i, hq, hij⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hj, e, i, hq, hi, hsw⟩))
  obtain ⟨DL, hDL⟩ : ∃ DL : Finset V,
      ∀ v : V, v ∈ DL ↔ (Sum.inl v : V ⊕ (DartOf G × Fin 3)) ∈ D :=
    ⟨Finset.univ.filter (fun (v : V) => (Sum.inl v : V ⊕ (DartOf G × Fin 3)) ∈ D),
      fun (v : V) => ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩⟩⟩
  obtain ⟨DR, hDR⟩ : ∃ DR : Finset (DartOf G × Fin 3),
      ∀ p : DartOf G × Fin 3, p ∈ DR ↔ (Sum.inr p : V ⊕ (DartOf G × Fin 3)) ∈ D :=
    ⟨Finset.univ.filter
        (fun (p : DartOf G × Fin 3) => (Sum.inr p : V ⊕ (DartOf G × Fin 3)) ∈ D),
      fun (p : DartOf G × Fin 3) => ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩⟩⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset (DartOf G), ∀ d : DartOf G,
      d ∈ J ↔ 1 < (DR.filter (fun (p : DartOf G × Fin 3) => p.1 = d)).card :=
    ⟨Finset.univ.filter (fun (d : DartOf G) =>
        1 < (DR.filter (fun (p : DartOf G × Fin 3) => p.1 = d)).card),
      fun (d : DartOf G) => ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩⟩⟩
  have hfibmem : ∀ (d : DartOf G) (a : Fin 3),
      (Sum.inr (d, a) : V ⊕ (DartOf G × Fin 3)) ∈ D →
        (d, a) ∈ DR.filter (fun (p : DartOf G × Fin 3) => p.1 = d) :=
    fun (d : DartOf G) (a : Fin 3) ha => Finset.mem_filter.mpr ⟨(hDR (d, a)).mpr ha, rfl⟩
  have htwo : ∀ (d : DartOf G) (a b : Fin 3),
      (Sum.inr (d, a) : V ⊕ (DartOf G × Fin 3)) ∈ D →
        (Sum.inr (d, b) : V ⊕ (DartOf G × Fin 3)) ∈ D → a.1 ≠ b.1 →
          1 < (DR.filter (fun (p : DartOf G × Fin 3) => p.1 = d)).card := by
    intro d a b ha hb hne
    have n0 : ((d, a) : DartOf G × Fin 3) ≠ (d, b) :=
      fun h => hne (congrArg Fin.val (Prod.mk.inj h).2)
    first
      | exact Finset.one_lt_card.mpr ⟨(d, a), hfibmem d a ha, (d, b), hfibmem d b hb, n0⟩
      | exact Finset.one_lt_card_iff.mpr ⟨(d, a), (d, b), hfibmem d a ha, hfibmem d b hb, n0⟩
  -- the set dominates `G`
  have hBdom : IsDominating G (DL ∪ J.image (fun (d : DartOf G) => d.1.1)) := by
    intro u
    rcases hD (Sum.inl u) with h | ⟨q, hq, hadj⟩
    · exact Or.inl (Finset.mem_union.mpr (Or.inl ((hDL u).mpr h)))
    · rcases q with v | ⟨d, j⟩
      · exact absurd hadj (sub_not_adj_inl_inl G v u)
      · obtain ⟨hj0, hdu⟩ := (sub_adj_inr_inl G d j u).mp hadj
        by_cases hdJ : d ∈ J
        · exact Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨d, hdJ, hdu⟩)))
        · have hnot : ¬ 1 < (DR.filter (fun (p : DartOf G × Fin 3) => p.1 = d)).card :=
            fun h => hdJ ((hJ d).mpr h)
          rcases hdom d 2 with h | ⟨h, -⟩ | ⟨i, hi, hij⟩ | ⟨-, e, i, hei, hi2, hsw⟩
          · exact absurd (htwo d 2 j h hq (by omega)) hnot
          · omega
          · have hi3 := i.2
            exact absurd (htwo d i j hi hq (by omega)) hnot
          · have hue : e.1.2 = u := (congrArg Prod.fst hsw).symm.trans hdu
            have hadjG : G.Adj e.1.1 u := by
              rw [← hue]
              exact e.2
            have heB : e.1.1 ∈ DL ∪ J.image (fun (d : DartOf G) => d.1.1) := by
              by_cases hc : (Sum.inl e.1.1 : V ⊕ (DartOf G × Fin 3)) ∈ D
              · exact Finset.mem_union.mpr (Or.inl ((hDL e.1.1).mpr hc))
              · have heJ : e ∈ J := by
                  rw [hJ e]
                  rcases hdom e 0 with h | ⟨-, h⟩ | ⟨i', hi', hij'⟩ | ⟨h, -⟩
                  · exact htwo e 0 i h hei (by omega)
                  · exact absurd h hc
                  · have hi3' := i'.2
                    exact htwo e i' i hi' hei (by omega)
                  · omega
                exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨e, heJ, rfl⟩))
            exact Or.inr ⟨e.1.1, heB, hadjG⟩
  -- every ordered pair has a subdivision vertex in `D`, and two when it is in `J`
  have hfib : ∀ d : DartOf G, 1 + (if d ∈ J then 1 else 0) ≤
      (DR.filter (fun (p : DartOf G × Fin 3) => p.1 = d)).card := by
    intro d
    have hex : ∃ i : Fin 3, (Sum.inr (d, i) : V ⊕ (DartOf G × Fin 3)) ∈ D := by
      rcases hdom d 1 with h | ⟨h, -⟩ | ⟨i, hi, -⟩ | ⟨h, -⟩
      · exact ⟨1, h⟩
      · omega
      · exact ⟨i, hi⟩
      · omega
    obtain ⟨i, hi⟩ := hex
    have hpos : 0 < (DR.filter (fun (p : DartOf G × Fin 3) => p.1 = d)).card :=
      Finset.card_pos.mpr ⟨(d, i), hfibmem d i hi⟩
    split_ifs with hdJ
    · have h2 := (hJ d).mp hdJ
      omega
    · omega
  have hDRcard : DR.card =
      ∑ d : DartOf G, (DR.filter (fun (p : DartOf G × Fin 3) => p.1 = d)).card := by
    first
      | exact Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ p.1)
      | exact Finset.card_eq_sum_card_fiberwise (by intro p _; simp)
  have hsum : ∑ d : DartOf G, (1 + (if d ∈ J then 1 else 0)) ≤
      ∑ d : DartOf G, (DR.filter (fun (p : DartOf G × Fin 3) => p.1 = d)).card :=
    Finset.sum_le_sum (fun d _ => hfib d)
  have hJsum : ∑ d : DartOf G, (if d ∈ J then 1 else 0) = J.card := by
    have e : Finset.univ.filter (fun (d : DartOf G) => d ∈ J) = J := by
      ext d
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩⟩
    first
      | rw [← Finset.card_filter, e]
      | simp
  have hleft : ∑ d : DartOf G, (1 + (if d ∈ J then 1 else 0)) =
      Fintype.card (DartOf G) + J.card := by
    have h1 : ∑ d : DartOf G, (1 : ℕ) = Fintype.card (DartOf G) := by simp
    rw [Finset.sum_add_distrib, hJsum, h1]
  have hB1 : (DL ∪ J.image (fun (d : DartOf G) => d.1.1)).card ≤ DL.card + J.card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _)
  have hsplit : DL.card + DR.card = D.card := by
    have e : DL.disjSum DR = D := by
      ext q
      rcases q with v | p
      · rw [Finset.inl_mem_disjSum]
        exact hDL v
      · rw [Finset.inr_mem_disjSum]
        exact hDR p
    rw [← e, Finset.card_disjSum]
  refine ⟨DL ∪ J.image (fun (d : DartOf G) => d.1.1), hBdom, ?_⟩
  omega

/-- `γ(subdivide G) ≤ b + |DartOf G|` exactly when `γ(G) ≤ b`; `|DartOf G|` is twice the number
of edges. -/
theorem subdivide_yes_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype (DartOf G)]
    (b : ℕ) :
    (∃ D : Finset (V ⊕ (DartOf G × Fin 3)), IsDominating (subdivide G) D ∧
        D.card ≤ b + Fintype.card (DartOf G)) ↔
      ∃ B : Finset V, IsDominating G B ∧ B.card ≤ b := by
  constructor
  · rintro ⟨D, hD, hcard⟩
    obtain ⟨B, hB, hle⟩ := subdivide_lower G D hD
    exact ⟨B, hB, by omega⟩
  · rintro ⟨B, hB, hcard⟩
    obtain ⟨D, hD, hle⟩ := subdivide_upper G B hB
    exact ⟨D, hD, by omega⟩

/-! ## The combined reduction -/

/-- The combined reduction for odd `k ≥ 3`. Let `G` be any graph in which every vertex has at
most `k` neighbours. Then `regularize k (parityFix (subdivide G))` is `k`-regular and
triangle-free, and for every `b`, `γ(G) ≤ b` exactly when its domination number is at most `b`
plus the number of ordered pairs of adjacent vertices of `G` plus twice the number of attached
gadgets. -/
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
  have hle' : ∀ q : V ⊕ (DartOf G × Fin 3), vdeg (subdivide G) q ≤ k := by
    intro q
    rcases q with u | ⟨d, j⟩
    · exact le_trans (vdeg_subdivide_inl G u) (hle u)
    · exact le_trans (vdeg_subdivide_inr G d j) (by omega)
  obtain ⟨h1, h2, h3⟩ :=
    oddRegular_reduction k hk3 hodd (subdivide G) (subdivide_noTriangle G) hle'
  exact ⟨h1, h2, fun (b : ℕ) =>
    (h3 (b + Fintype.card (DartOf G))).trans (subdivide_yes_iff G b)⟩

end Vega
