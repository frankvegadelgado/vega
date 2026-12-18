module

public import Vega.RegularTriangleFree

@[expose] public section

/-!
# Dominating Set on `k`-regular triangle-free graphs, for even `k`

For even `k` a gadget joined to one vertex by one edge cannot have all its vertices of even
degree, so the vertices with an odd number of neighbours are repaired in pairs.

* `attachP G Q P w`: one copy of the gadget `Q` for every index `i`; the port `x` of the copy `i`
  is joined to the vertex `w i x` of `G` (different ports may go to different vertices).
* `IsStrongGadget Q P c₁ c₂`: `c₁ ≠ c₂` dominate `Q`, and for every vertex `y` some vertex that is
  not a port and has no port among its neighbours is neither `y` nor a neighbour of `y`. Then
  every dominating set contains two vertices of each copy that are not ports.
* `attachP_yes_iff`: for such a gadget, `γ(attachP G Q P w) = γ(G) + 2 |ι|`.
* `WGadget`: a cycle `y, l₁, m₁, t, m₂, l₂` with two more vertices `a`, `b` adjacent to `y`; the
  ports are `a` and `b`.
* `dbl G`: two disjoint copies of `G`; `γ(dbl G) = 2 γ(G)`.
* `evenFix G`: for every vertex `u` of `G` with an odd number of neighbours, one copy of
  `WGadget` joins the two copies of `u` in `dbl G`. Afterwards every vertex has an even number of
  neighbours.
* `maxDegree_evenRegular_reduction`: for even `k ≥ 4` and any graph `G` in which every vertex has
  at most `k` neighbours, `regularize k (evenFix (subdivide G))` is `k`-regular and
  triangle-free, and `γ(G) ≤ b` exactly when its domination number is at most
  `2 (b + |DartOf G|)` plus twice the number of gadgets.
-/

namespace Vega

/-! ## Attaching copies of a gadget whose ports go to given vertices -/

/-- The relation behind `attachP`. -/
def attachPRel {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop)
    (w : ι → W → V) : V ⊕ (ι × W) → V ⊕ (ι × W) → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl u, Sum.inr (i, x) => P x ∧ w i x = u
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr (i, x), Sum.inr (j, y) => i = j ∧ Q.Adj x y

/-- The graph `G` with one copy of `Q` for every index `i`; the port `x` of the copy `i` is
joined to the vertex `w i x` of `G`. -/
def attachP {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop)
    (w : ι → W → V) : SimpleGraph (V ⊕ (ι × W)) :=
  SimpleGraph.fromRel (attachPRel G Q P w)

theorem attachP_adj_inl_inl {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W)
    (P : W → Prop) (w : ι → W → V) (u v : V) :
    (attachP G Q P w).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := by
  unfold attachP
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · have h' : G.Adj v u := h
      exact h'.symm
  · intro h
    exact ⟨fun he => G.ne_of_adj h (Sum.inl.inj he), Or.inl h⟩

theorem attachP_adj_inl_inr {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W)
    (P : W → Prop) (w : ι → W → V) (u : V) (i : ι) (x : W) :
    (attachP G Q P w).Adj (Sum.inl u) (Sum.inr (i, x)) ↔ (P x ∧ w i x = u) := by
  unfold attachP
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact (h : False).elim
  · intro h
    exact ⟨fun he => by cases he, Or.inl h⟩

theorem attachP_adj_inr_inl {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W)
    (P : W → Prop) (w : ι → W → V) (i : ι) (x : W) (u : V) :
    (attachP G Q P w).Adj (Sum.inr (i, x)) (Sum.inl u) ↔ (P x ∧ w i x = u) :=
  (SimpleGraph.adj_comm _ _ _).trans (attachP_adj_inl_inr G Q P w u i x)

theorem attachP_adj_inr_inr {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W)
    (P : W → Prop) (w : ι → W → V) (i : ι) (x : W) (j : ι) (y : W) :
    (attachP G Q P w).Adj (Sum.inr (i, x)) (Sum.inr (j, y)) ↔ (i = j ∧ Q.Adj x y) := by
  unfold attachP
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

/-- If `G` and the gadget have no triangle and no two ports are adjacent, then `attachP` has no
triangle. -/
theorem attachP_noTriangle {V ι W : Type*} (G : SimpleGraph V) (Q : SimpleGraph W)
    (P : W → Prop) (w : ι → W → V) (hG : NoTriangle G) (hQ : NoTriangle Q)
    (hP : ∀ x y : W, P x → P y → ¬ Q.Adj x y) : NoTriangle (attachP G Q P w) := by
  intro a b c hab hbc hac
  rcases a with u | ⟨i, x⟩
  · rcases b with v | ⟨j, y⟩
    · rcases c with t | ⟨l, z⟩
      · exact hG u v t ((attachP_adj_inl_inl G Q P w u v).mp hab)
          ((attachP_adj_inl_inl G Q P w v t).mp hbc) ((attachP_adj_inl_inl G Q P w u t).mp hac)
      · have h1 := (attachP_adj_inl_inr G Q P w v l z).mp hbc
        have h2 := (attachP_adj_inl_inr G Q P w u l z).mp hac
        have huv := (attachP_adj_inl_inl G Q P w u v).mp hab
        exact G.ne_of_adj huv (h2.2.symm.trans h1.2)
    · rcases c with t | ⟨l, z⟩
      · have h1 := (attachP_adj_inl_inr G Q P w u j y).mp hab
        have h2 := (attachP_adj_inr_inl G Q P w j y t).mp hbc
        have hut := (attachP_adj_inl_inl G Q P w u t).mp hac
        exact G.ne_of_adj hut (h1.2.symm.trans h2.2)
      · have h1 := (attachP_adj_inl_inr G Q P w u j y).mp hab
        have h2 := (attachP_adj_inr_inr G Q P w j y l z).mp hbc
        have h3 := (attachP_adj_inl_inr G Q P w u l z).mp hac
        exact hP y z h1.1 h3.1 h2.2
  · rcases b with v | ⟨j, y⟩
    · rcases c with t | ⟨l, z⟩
      · have h1 := (attachP_adj_inr_inl G Q P w i x v).mp hab
        have h2 := (attachP_adj_inr_inl G Q P w i x t).mp hac
        have hvt := (attachP_adj_inl_inl G Q P w v t).mp hbc
        exact G.ne_of_adj hvt (h1.2.symm.trans h2.2)
      · have h1 := (attachP_adj_inr_inl G Q P w i x v).mp hab
        have h2 := (attachP_adj_inl_inr G Q P w v l z).mp hbc
        have h3 := (attachP_adj_inr_inr G Q P w i x l z).mp hac
        exact hP x z h1.1 h2.1 h3.2
    · rcases c with t | ⟨l, z⟩
      · have h1 := (attachP_adj_inr_inr G Q P w i x j y).mp hab
        have h2 := (attachP_adj_inr_inl G Q P w j y t).mp hbc
        have h3 := (attachP_adj_inr_inl G Q P w i x t).mp hac
        exact hP x y h3.1 h2.1 h1.2
      · have h1 := (attachP_adj_inr_inr G Q P w i x j y).mp hab
        have h2 := (attachP_adj_inr_inr G Q P w j y l z).mp hbc
        have h3 := (attachP_adj_inr_inr G Q P w i x l z).mp hac
        exact hQ x y z h1.2 h2.2 h3.2

/-- The number of neighbours of a vertex `u` of `G` in `attachP`: its neighbours in `G` plus the
ports joined to `u`, listed by `F`. -/
theorem vdeg_attachP_inl {V ι W : Type*} [Fintype V] [Fintype ι] [Fintype W]
    (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop) (w : ι → W → V) (u : V)
    (F : Finset (ι × W)) (hF : ∀ p : ι × W, p ∈ F ↔ (P p.2 ∧ w p.1 p.2 = u)) :
    vdeg (attachP G Q P w) (Sum.inl u) = vdeg G u + F.card := by
  obtain ⟨N, hN, hc⟩ := vdeg_spec G u
  have hM : ∀ q : V ⊕ (ι × W),
      q ∈ N.disjSum F ↔ (attachP G Q P w).Adj (Sum.inl u) q := by
    intro q
    rcases q with v | ⟨i, x⟩
    · rw [Finset.inl_mem_disjSum, attachP_adj_inl_inl]
      exact hN v
    · rw [Finset.inr_mem_disjSum, attachP_adj_inl_inr]
      exact hF (i, x)
  rw [vdeg_eq_card (attachP G Q P w) (Sum.inl u) _ hM, Finset.card_disjSum, hc]

/-- The number of neighbours of the vertex `x` of the copy `i` in `attachP`: its neighbours in
the gadget plus the vertex `w i x` when `x` is a port. -/
theorem vdeg_attachP_inr {V ι W : Type*} [Fintype V] [Fintype ι] [Fintype W]
    (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop) (w : ι → W → V) (i : ι) (x : W)
    (A : Finset V) (hA : ∀ v : V, v ∈ A ↔ (P x ∧ w i x = v)) :
    vdeg (attachP G Q P w) (Sum.inr (i, x)) = A.card + vdeg Q x := by
  obtain ⟨N, hN, hc⟩ := vdeg_spec Q x
  have hM : ∀ q : V ⊕ (ι × W),
      q ∈ A.disjSum (({i} : Finset ι) ×ˢ N) ↔ (attachP G Q P w).Adj (Sum.inr (i, x)) q := by
    intro q
    rcases q with v | ⟨j, y⟩
    · rw [Finset.inl_mem_disjSum, attachP_adj_inr_inl]
      exact hA v
    · rw [Finset.inr_mem_disjSum, attachP_adj_inr_inr]
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
        exact ⟨(Finset.mem_singleton.mp h1).symm, (hN y).mp h2⟩
      · rintro ⟨h1, h2⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h1.symm, (hN y).mpr h2⟩
  rw [vdeg_eq_card (attachP G Q P w) (Sum.inr (i, x)) _ hM, Finset.card_disjSum,
    Finset.card_product, Finset.card_singleton, one_mul, hc]

/-- The properties of a gadget whose ports may be joined to different vertices: `c₁ ≠ c₂`
dominate `Q`; for every vertex `y` some vertex `t` that is not a port and has no port among its
neighbours is neither `y` nor a neighbour of `y`. -/
structure IsStrongGadget {W : Type*} (Q : SimpleGraph W) (P : W → Prop) (c₁ c₂ : W) : Prop where
  ne : c₁ ≠ c₂
  dom : ∀ x : W, x = c₁ ∨ x = c₂ ∨ Q.Adj c₁ x ∨ Q.Adj c₂ x
  far : ∀ y : W, ∃ t : W, ¬ P t ∧ (∀ p : W, P p → ¬ Q.Adj p t) ∧ t ≠ y ∧ ¬ Q.Adj y t

theorem attachP_upper {V ι W : Type*} [Fintype V] [Fintype ι] [Fintype W]
    (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop) (w : ι → W → V) (c₁ c₂ : W)
    (hg : IsStrongGadget Q P c₁ c₂) (B : Finset V) (hB : IsDominating G B) :
    ∃ D : Finset (V ⊕ (ι × W)), IsDominating (attachP G Q P w) D ∧
      D.card ≤ B.card + 2 * Fintype.card ι := by
  classical
  refine ⟨B.disjSum ((Finset.univ : Finset ι) ×ˢ ({c₁, c₂} : Finset W)), ?_, ?_⟩
  · intro q
    rcases q with u | ⟨i, x⟩
    · rcases hB u with h | ⟨v, hv, hadj⟩
      · exact Or.inl (Finset.inl_mem_disjSum.mpr h)
      · exact Or.inr ⟨Sum.inl v, Finset.inl_mem_disjSum.mpr hv,
          (attachP_adj_inl_inl G Q P w v u).mpr hadj⟩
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
      · exact Or.inr ⟨Sum.inr (i, c₁), h1, (attachP_adj_inr_inr G Q P w i c₁ i x).mpr ⟨rfl, h⟩⟩
      · exact Or.inr ⟨Sum.inr (i, c₂), h2, (attachP_adj_inr_inr G Q P w i c₂ i x).mpr ⟨rfl, h⟩⟩
  · rw [Finset.card_disjSum, Finset.card_product, Finset.card_univ, Finset.card_pair hg.ne]
    omega

/-- From a dominating set `D` of `attachP`, a dominating set of `G` with at least `2 |ι|` fewer
vertices: the vertices of `D` in `G`, plus `w i x` for every port `x` of a copy `i` that lies in
`D`. Every copy contains two vertices of `D` that are not ports. -/
theorem attachP_lower {V ι W : Type*} [Fintype V] [Fintype ι] [Fintype W]
    (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop) (w : ι → W → V) (c₁ c₂ : W)
    (hg : IsStrongGadget Q P c₁ c₂) (D : Finset (V ⊕ (ι × W)))
    (hD : IsDominating (attachP G Q P w) D) :
    ∃ B : Finset V, IsDominating G B ∧ B.card + 2 * Fintype.card ι ≤ D.card := by
  classical
  have hstep : ∀ (i : ι) (t : W), ¬ P t →
      ∃ e : W, (Sum.inr (i, e) : V ⊕ (ι × W)) ∈ D ∧ (e = t ∨ Q.Adj e t) := by
    intro i t hPt
    rcases hD (Sum.inr (i, t)) with h | ⟨d, hd, hadj⟩
    · exact ⟨t, h, Or.inl rfl⟩
    · rcases d with u | ⟨j, e⟩
      · exact absurd ((attachP_adj_inl_inr G Q P w u i t).mp hadj).1 hPt
      · obtain ⟨hji, hQ⟩ := (attachP_adj_inr_inr G Q P w j e i t).mp hadj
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
  obtain ⟨DP, hDP⟩ : ∃ DP : Finset (ι × W),
      ∀ p : ι × W, p ∈ DP ↔ ((Sum.inr p : V ⊕ (ι × W)) ∈ D ∧ P p.2) :=
    ⟨Finset.univ.filter (fun (p : ι × W) => (Sum.inr p : V ⊕ (ι × W)) ∈ D ∧ P p.2),
      fun (p : ι × W) => ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩⟩⟩
  have hBdom : IsDominating G (DL ∪ DP.image (fun (p : ι × W) => w p.1 p.2)) := by
    intro u
    rcases hD (Sum.inl u) with h | ⟨d, hd, hadj⟩
    · exact Or.inl (Finset.mem_union.mpr (Or.inl ((hDL u).mpr h)))
    · rcases d with v | ⟨i, x⟩
      · exact Or.inr ⟨v, Finset.mem_union.mpr (Or.inl ((hDL v).mpr hd)),
          (attachP_adj_inl_inl G Q P w v u).mp hadj⟩
      · obtain ⟨hPx, hw⟩ := (attachP_adj_inr_inl G Q P w i x u).mp hadj
        exact Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨(i, x), (hDP (i, x)).mpr ⟨hd, hPx⟩, hw⟩)))
  have hfib : ∀ i : ι, 2 + (DP.filter (fun (p : ι × W) => p.1 = i)).card ≤
      (DR.filter (fun (p : ι × W) => p.1 = i)).card := by
    intro i
    have hmem : ∀ e : W, (Sum.inr (i, e) : V ⊕ (ι × W)) ∈ D →
        (i, e) ∈ DR.filter (fun (p : ι × W) => p.1 = i) :=
      fun (e : W) he => Finset.mem_filter.mpr ⟨(hDR (i, e)).mpr he, rfl⟩
    obtain ⟨t0, ht0P, ht0far, -, -⟩ := hg.far c₁
    obtain ⟨e1, he1, he1t⟩ := hstep i t0 ht0P
    have he1P : ¬ P e1 := by
      intro hP1
      rcases he1t with h | h
      · rw [h] at hP1
        exact ht0P hP1
      · exact ht0far e1 hP1 h
    obtain ⟨t1, ht1P, ht1far, ht1ne, ht1adj⟩ := hg.far e1
    obtain ⟨e2, he2, he2t⟩ := hstep i t1 ht1P
    have he2P : ¬ P e2 := by
      intro hP2
      rcases he2t with h | h
      · rw [h] at hP2
        exact ht1P hP2
      · exact ht1far e2 hP2 h
    have h12 : e1 ≠ e2 := by
      intro h
      rw [← h] at he2t
      rcases he2t with h' | h'
      · exact ht1ne h'.symm
      · exact ht1adj h'
    have n0 : ((i, e1) : ι × W) ≠ (i, e2) := fun h => h12 (Prod.mk.inj h).2
    have hsub : ({(i, e1), (i, e2)} : Finset (ι × W)) ∪
        DP.filter (fun (p : ι × W) => p.1 = i) ⊆ DR.filter (fun (p : ι × W) => p.1 = i) := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · rcases Finset.mem_insert.mp h with h' | h'
        · rw [h']
          exact hmem e1 he1
        · rw [Finset.mem_singleton.mp h']
          exact hmem e2 he2
      · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨(hDR p).mpr ((hDP p).mp hp1).1, hp2⟩
    have hdisj : Disjoint ({(i, e1), (i, e2)} : Finset (ι × W))
        (DP.filter (fun (p : ι × W) => p.1 = i)) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      have hPp : P p.2 := ((hDP p).mp (Finset.mem_filter.mp hq).1).2
      rcases Finset.mem_insert.mp hp with h' | h'
      · rw [h'] at hPp
        exact he1P hPp
      · rw [Finset.mem_singleton.mp h'] at hPp
        exact he2P hPp
    have hc : (({(i, e1), (i, e2)} : Finset (ι × W)) ∪
        DP.filter (fun (p : ι × W) => p.1 = i)).card =
          2 + (DP.filter (fun (p : ι × W) => p.1 = i)).card := by
      first
        | rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair n0]
        | rw [Finset.card_union_eq_card_add_card.mpr hdisj, Finset.card_pair n0]
    have hle := Finset.card_le_card hsub
    rw [hc] at hle
    exact hle
  have hDRcard : DR.card = ∑ i : ι, (DR.filter (fun (p : ι × W) => p.1 = i)).card := by
    first
      | exact Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ p.1)
      | exact Finset.card_eq_sum_card_fiberwise (by intro p _; simp)
  have hDPcard : DP.card = ∑ i : ι, (DP.filter (fun (p : ι × W) => p.1 = i)).card := by
    first
      | exact Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ p.1)
      | exact Finset.card_eq_sum_card_fiberwise (by intro p _; simp)
  have hsum : ∑ i : ι, (2 + (DP.filter (fun (p : ι × W) => p.1 = i)).card) ≤
      ∑ i : ι, (DR.filter (fun (p : ι × W) => p.1 = i)).card :=
    Finset.sum_le_sum (fun i _ => hfib i)
  have hleft : ∑ i : ι, (2 + (DP.filter (fun (p : ι × W) => p.1 = i)).card) =
      Fintype.card ι * 2 + DP.card := by
    have h2 : ∑ i : ι, (2 : ℕ) = Fintype.card ι * 2 := by simp
    rw [Finset.sum_add_distrib, h2, ← hDPcard]
  have hB1 : (DL ∪ DP.image (fun (p : ι × W) => w p.1 p.2)).card ≤ DL.card + DP.card :=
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
  refine ⟨DL ∪ DP.image (fun (p : ι × W) => w p.1 p.2), hBdom, ?_⟩
  omega

/-- For a strong gadget, `γ(attachP G Q P w) ≤ b + 2 |ι|` exactly when `γ(G) ≤ b`. -/
theorem attachP_yes_iff {V ι W : Type*} [Fintype V] [Fintype ι] [Fintype W]
    (G : SimpleGraph V) (Q : SimpleGraph W) (P : W → Prop) (w : ι → W → V) (c₁ c₂ : W)
    (hg : IsStrongGadget Q P c₁ c₂) (b : ℕ) :
    (∃ D : Finset (V ⊕ (ι × W)), IsDominating (attachP G Q P w) D ∧
        D.card ≤ b + 2 * Fintype.card ι) ↔
      ∃ B : Finset V, IsDominating G B ∧ B.card ≤ b := by
  constructor
  · rintro ⟨D, hD, hcard⟩
    obtain ⟨B, hB, hle⟩ := attachP_lower G Q P w c₁ c₂ hg D hD
    exact ⟨B, hB, by omega⟩
  · rintro ⟨B, hB, hcard⟩
    obtain ⟨D, hD, hle⟩ := attachP_upper G Q P w c₁ c₂ hg B hB
    exact ⟨D, hD, by omega⟩

/-! ## The gadget that joins two vertices -/

/-- The edges of `WGadget`: `0 = a`, `1 = b`, `2 = y`, and the cycle `2, 3, 4, 5, 6, 7`. -/
def wEdges : List (ℕ × ℕ) :=
  [(0, 2), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 2)]

/-- Adjacency of `WGadget` as a Boolean. -/
def wAdjB (a b : Fin 8) : Bool :=
  wEdges.contains (a.1, b.1) || wEdges.contains (b.1, a.1)

/-- A cycle on six vertices with two more vertices `a = 0`, `b = 1` adjacent to the vertex `2`
of the cycle. -/
def WGadget : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel (fun (a b : Fin 8) => wAdjB a b = true)

theorem wAdjB_symm : ∀ a b : Fin 8, wAdjB a b = wAdjB b a := by decide

theorem wAdjB_irrefl : ∀ a : Fin 8, wAdjB a a = false := by decide

theorem wGadget_adj (a b : Fin 8) : WGadget.Adj a b ↔ wAdjB a b = true := by
  unfold WGadget
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · have h' : wAdjB b a = true := h
      rw [wAdjB_symm a b]
      exact h'
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro he
    rw [he, wAdjB_irrefl b] at h
    cases h

theorem wDom : ∀ q : Fin 8, q = 2 ∨ q = 5 ∨ wAdjB 2 q = true ∨ wAdjB 5 q = true := by decide

theorem wFar : ∀ y : Fin 8, ∃ t : Fin 8, ¬ (t = 0 ∨ t = 1) ∧ wAdjB 0 t = false ∧
    wAdjB 1 t = false ∧ t ≠ y ∧ wAdjB y t = false := by decide

theorem wNoTri : ∀ a b c : Fin 8,
    wAdjB a b = true → wAdjB b c = true → wAdjB a c = true → False := by decide

theorem wPorts : ∀ x y : Fin 8, (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) → wAdjB x y = false := by
  decide

theorem wDegPort : ∀ v : Fin 8, (v = 0 ∨ v = 1) →
    (Finset.univ.filter (fun (u : Fin 8) => wAdjB v u = true)).card = 1 := by decide

theorem wDegInner : ∀ v : Fin 8, ¬ (v = 0 ∨ v = 1) →
    ((Finset.univ.filter (fun (u : Fin 8) => wAdjB v u = true)).card = 2 ∨
      (Finset.univ.filter (fun (u : Fin 8) => wAdjB v u = true)).card = 4) := by decide

/-- `WGadget` with the ports `a = 0`, `b = 1` is a strong gadget; the vertices `2` and `5`
dominate it. -/
theorem wGadget_isStrongGadget :
    IsStrongGadget WGadget (fun (q : Fin 8) => q = 0 ∨ q = 1) 2 5 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro x
    rcases wDom x with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ((wGadget_adj 2 x).mpr h)))
    · exact Or.inr (Or.inr (Or.inr ((wGadget_adj 5 x).mpr h)))
  · intro y
    obtain ⟨t, hP, h0, h1, hy, hadj⟩ := wFar y
    refine ⟨t, hP, ?_, hy, ?_⟩
    · intro p hp h
      have hp' : p = 0 ∨ p = 1 := hp
      rcases hp' with hp0 | hp1
      · rw [hp0, wGadget_adj, h0] at h
        cases h
      · rw [hp1, wGadget_adj, h1] at h
        cases h
    · intro h
      rw [wGadget_adj, hadj] at h
      cases h

theorem wGadget_noTriangle : NoTriangle WGadget :=
  fun (a b c : Fin 8) hab hbc hac =>
    wNoTri a b c ((wGadget_adj a b).mp hab) ((wGadget_adj b c).mp hbc) ((wGadget_adj a c).mp hac)

theorem wGadget_ports (x y : Fin 8) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    ¬ WGadget.Adj x y := by
  intro h
  rw [wGadget_adj, wPorts x y hx hy] at h
  cases h

theorem vdeg_wGadget (v : Fin 8) :
    vdeg WGadget v = (Finset.univ.filter (fun (u : Fin 8) => wAdjB v u = true)).card :=
  vdeg_eq_card WGadget v (Finset.univ.filter (fun (u : Fin 8) => wAdjB v u = true))
    (fun (u : Fin 8) => by
      rw [Finset.mem_filter, wGadget_adj]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ u, h⟩⟩)

/-! ## Two disjoint copies -/

/-- The relation behind `dbl`. -/
def dblRel {V : Type*} (G : SimpleGraph V) : V ⊕ V → V ⊕ V → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inr u, Sum.inr v => G.Adj u v
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr _, Sum.inl _ => False

/-- Two disjoint copies of `G`. -/
def dbl {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) :=
  SimpleGraph.fromRel (dblRel G)

theorem dbl_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (dbl G).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := by
  unfold dbl
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · have h' : G.Adj v u := h
      exact h'.symm
  · intro h
    exact ⟨fun he => G.ne_of_adj h (Sum.inl.inj he), Or.inl h⟩

theorem dbl_adj_inr_inr {V : Type*} (G : SimpleGraph V) (u v : V) :
    (dbl G).Adj (Sum.inr u) (Sum.inr v) ↔ G.Adj u v := by
  unfold dbl
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · have h' : G.Adj v u := h
      exact h'.symm
  · intro h
    exact ⟨fun he => G.ne_of_adj h (Sum.inr.inj he), Or.inl h⟩

theorem dbl_not_adj_inl_inr {V : Type*} (G : SimpleGraph V) (u v : V) :
    ¬ (dbl G).Adj (Sum.inl u) (Sum.inr v) := by
  unfold dbl
  rw [SimpleGraph.fromRel_adj]
  rintro ⟨-, h | h⟩
  · exact h
  · exact h

theorem dbl_not_adj_inr_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    ¬ (dbl G).Adj (Sum.inr u) (Sum.inl v) :=
  fun h => dbl_not_adj_inl_inr G v u h.symm

theorem dbl_noTriangle {V : Type*} (G : SimpleGraph V) (hG : NoTriangle G) :
    NoTriangle (dbl G) := by
  intro a b c hab hbc hac
  rcases a with u | u
  · rcases b with v | v
    · rcases c with t | t
      · exact hG u v t ((dbl_adj_inl_inl G u v).mp hab) ((dbl_adj_inl_inl G v t).mp hbc)
          ((dbl_adj_inl_inl G u t).mp hac)
      · exact dbl_not_adj_inl_inr G u t hac
    · exact dbl_not_adj_inl_inr G u v hab
  · rcases b with v | v
    · exact dbl_not_adj_inr_inl G u v hab
    · rcases c with t | t
      · exact dbl_not_adj_inr_inl G u t hac
      · exact hG u v t ((dbl_adj_inr_inr G u v).mp hab) ((dbl_adj_inr_inr G v t).mp hbc)
          ((dbl_adj_inr_inr G u t).mp hac)

theorem vdeg_dbl_inl {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    vdeg (dbl G) (Sum.inl u) = vdeg G u := by
  obtain ⟨N, hN, hc⟩ := vdeg_spec G u
  have hM : ∀ q : V ⊕ V, q ∈ N.disjSum (∅ : Finset V) ↔ (dbl G).Adj (Sum.inl u) q := by
    intro q
    rcases q with v | v
    · rw [Finset.inl_mem_disjSum, dbl_adj_inl_inl]
      exact hN v
    · rw [Finset.inr_mem_disjSum]
      exact ⟨fun h => absurd h (by simp), fun h => absurd h (dbl_not_adj_inl_inr G u v)⟩
  have h := vdeg_eq_card (dbl G) (Sum.inl u) _ hM
  rw [Finset.card_disjSum, Finset.card_empty] at h
  omega

theorem vdeg_dbl_inr {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    vdeg (dbl G) (Sum.inr u) = vdeg G u := by
  obtain ⟨N, hN, hc⟩ := vdeg_spec G u
  have hM : ∀ q : V ⊕ V, q ∈ (∅ : Finset V).disjSum N ↔ (dbl G).Adj (Sum.inr u) q := by
    intro q
    rcases q with v | v
    · rw [Finset.inl_mem_disjSum]
      exact ⟨fun h => absurd h (by simp), fun h => absurd h (dbl_not_adj_inr_inl G u v)⟩
    · rw [Finset.inr_mem_disjSum, dbl_adj_inr_inr]
      exact hN v
  have h := vdeg_eq_card (dbl G) (Sum.inr u) _ hM
  rw [Finset.card_disjSum, Finset.card_empty] at h
  omega

/-- `γ(dbl G) ≤ 2 b` exactly when `γ(G) ≤ b`. -/
theorem dbl_yes_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℕ) :
    (∃ D : Finset (V ⊕ V), IsDominating (dbl G) D ∧ D.card ≤ 2 * b) ↔
      ∃ B : Finset V, IsDominating G B ∧ B.card ≤ b := by
  classical
  constructor
  · rintro ⟨D, hD, hcard⟩
    obtain ⟨DL, hDL⟩ : ∃ DL : Finset V, ∀ v : V, v ∈ DL ↔ (Sum.inl v : V ⊕ V) ∈ D :=
      ⟨Finset.univ.filter (fun (v : V) => (Sum.inl v : V ⊕ V) ∈ D),
        fun (v : V) => ⟨fun h => (Finset.mem_filter.mp h).2,
          fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩⟩⟩
    obtain ⟨DR, hDR⟩ : ∃ DR : Finset V, ∀ v : V, v ∈ DR ↔ (Sum.inr v : V ⊕ V) ∈ D :=
      ⟨Finset.univ.filter (fun (v : V) => (Sum.inr v : V ⊕ V) ∈ D),
        fun (v : V) => ⟨fun h => (Finset.mem_filter.mp h).2,
          fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩⟩⟩
    have hsplit : DL.card + DR.card = D.card := by
      have e : DL.disjSum DR = D := by
        ext q
        rcases q with v | v
        · rw [Finset.inl_mem_disjSum]
          exact hDL v
        · rw [Finset.inr_mem_disjSum]
          exact hDR v
      rw [← e, Finset.card_disjSum]
    have hL : IsDominating G DL := by
      intro v
      rcases hD (Sum.inl v) with h | ⟨q, hq, hadj⟩
      · exact Or.inl ((hDL v).mpr h)
      · rcases q with u | u
        · exact Or.inr ⟨u, (hDL u).mpr hq, (dbl_adj_inl_inl G u v).mp hadj⟩
        · exact absurd hadj (dbl_not_adj_inr_inl G u v)
    have hR : IsDominating G DR := by
      intro v
      rcases hD (Sum.inr v) with h | ⟨q, hq, hadj⟩
      · exact Or.inl ((hDR v).mpr h)
      · rcases q with u | u
        · exact absurd hadj (dbl_not_adj_inl_inr G u v)
        · exact Or.inr ⟨u, (hDR u).mpr hq, (dbl_adj_inr_inr G u v).mp hadj⟩
    by_cases hb : DL.card ≤ b
    · exact ⟨DL, hL, hb⟩
    · exact ⟨DR, hR, by omega⟩
  · rintro ⟨B, hB, hcard⟩
    refine ⟨B.disjSum B, ?_, ?_⟩
    · intro q
      rcases q with v | v
      · rcases hB v with h | ⟨u, hu, hadj⟩
        · exact Or.inl (Finset.inl_mem_disjSum.mpr h)
        · exact Or.inr ⟨Sum.inl u, Finset.inl_mem_disjSum.mpr hu,
            (dbl_adj_inl_inl G u v).mpr hadj⟩
      · rcases hB v with h | ⟨u, hu, hadj⟩
        · exact Or.inl (Finset.inr_mem_disjSum.mpr h)
        · exact Or.inr ⟨Sum.inr u, Finset.inr_mem_disjSum.mpr hu,
            (dbl_adj_inr_inr G u v).mpr hadj⟩
    · rw [Finset.card_disjSum]
      omega

/-! ## Repairing the parity for even `k` -/

/-- The vertices with an odd number of neighbours. -/
abbrev OddIdx {V : Type*} [Fintype V] (G : SimpleGraph V) : Type _ :=
  {v : V // vdeg G v % 2 = 1}

/-- The port `a = 0` of the copy of `u` goes to the first copy of `u` and the port `b = 1` to
the second copy. -/
def evenW {V : Type*} [Fintype V] (G : SimpleGraph V) (i : OddIdx G) (x : Fin 8) : V ⊕ V :=
  if x = 0 then Sum.inl i.1 else Sum.inr i.1

/-- For every vertex `u` with an odd number of neighbours, a copy of `WGadget` joins the two
copies of `u` in `dbl G`. -/
noncomputable def evenFix {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph ((V ⊕ V) ⊕ (OddIdx G × Fin 8)) :=
  attachP (dbl G) WGadget (fun (q : Fin 8) => q = 0 ∨ q = 1) (evenW G)

/-- For even `k ≥ 4`, if every vertex of `G` has at most `k` neighbours, then every vertex of
`evenFix G` has an even number of neighbours, at most `k`. -/
theorem vdeg_evenFix {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk4 : 4 ≤ k)
    (heven : k % 2 = 0) (hle : ∀ v : V, vdeg G v ≤ k)
    (q : (V ⊕ V) ⊕ (OddIdx G × Fin 8)) :
    vdeg (evenFix G) q % 2 = 0 ∧ vdeg (evenFix G) q ≤ k := by
  rcases q with (u | u) | ⟨i, x⟩
  · have hle' := hle u
    have hd := vdeg_dbl_inl G u
    by_cases hu : vdeg G u % 2 = 1
    · have h : vdeg (evenFix G) (Sum.inl (Sum.inl u)) =
          vdeg (dbl G) (Sum.inl u) + ({((⟨u, hu⟩ : OddIdx G), (0 : Fin 8))} :
            Finset (OddIdx G × Fin 8)).card :=
        vdeg_attachP_inl (dbl G) WGadget (fun (q : Fin 8) => q = 0 ∨ q = 1) (evenW G)
          (Sum.inl u) _ (by
            rintro ⟨i, x⟩
            rw [Finset.mem_singleton]
            constructor
            · intro h
              have h1 : i = ⟨u, hu⟩ := (Prod.mk.inj h).1
              have h2 : x = 0 := (Prod.mk.inj h).2
              rw [h1, h2]
              refine ⟨Or.inl rfl, ?_⟩
              first
                | rfl
                | simp [evenW]
            · rintro ⟨-, hw⟩
              have hw' : evenW G i x = Sum.inl u := hw
              unfold evenW at hw'
              split_ifs at hw' with hx
              · have hi : i.1 = u := Sum.inl.inj hw'
                rw [hx]
                exact Prod.ext (Subtype.ext hi) rfl
              · cases hw')
      rw [Finset.card_singleton] at h
      constructor <;> omega
    · have h : vdeg (evenFix G) (Sum.inl (Sum.inl u)) =
          vdeg (dbl G) (Sum.inl u) + (∅ : Finset (OddIdx G × Fin 8)).card :=
        vdeg_attachP_inl (dbl G) WGadget (fun (q : Fin 8) => q = 0 ∨ q = 1) (evenW G)
          (Sum.inl u) _ (by
            rintro ⟨i, x⟩
            constructor
            · intro h
              exact absurd h (by simp)
            · rintro ⟨-, hw⟩
              exfalso
              have hw' : evenW G i x = Sum.inl u := hw
              unfold evenW at hw'
              split_ifs at hw' with hx
              · have hi : i.1 = u := Sum.inl.inj hw'
                have h2 : vdeg G i.1 % 2 = 1 := i.2
                rw [hi] at h2
                exact hu h2
              · cases hw')
      rw [Finset.card_empty] at h
      constructor <;> omega
  · have hle' := hle u
    have hd := vdeg_dbl_inr G u
    by_cases hu : vdeg G u % 2 = 1
    · have h : vdeg (evenFix G) (Sum.inl (Sum.inr u)) =
          vdeg (dbl G) (Sum.inr u) + ({((⟨u, hu⟩ : OddIdx G), (1 : Fin 8))} :
            Finset (OddIdx G × Fin 8)).card :=
        vdeg_attachP_inl (dbl G) WGadget (fun (q : Fin 8) => q = 0 ∨ q = 1) (evenW G)
          (Sum.inr u) _ (by
            rintro ⟨i, x⟩
            rw [Finset.mem_singleton]
            constructor
            · intro h
              have h1 : i = ⟨u, hu⟩ := (Prod.mk.inj h).1
              have h2 : x = 1 := (Prod.mk.inj h).2
              rw [h1, h2]
              refine ⟨Or.inr rfl, ?_⟩
              first
                | rfl
                | simp [evenW]
            · rintro ⟨hP, hw⟩
              have hP' : x = 0 ∨ x = 1 := hP
              have hw' : evenW G i x = Sum.inr u := hw
              unfold evenW at hw'
              split_ifs at hw' with hx
              · cases hw'
              · have hi : i.1 = u := Sum.inr.inj hw'
                rcases hP' with h0 | h1
                · exact absurd h0 hx
                · rw [h1]
                  exact Prod.ext (Subtype.ext hi) rfl)
      rw [Finset.card_singleton] at h
      constructor <;> omega
    · have h : vdeg (evenFix G) (Sum.inl (Sum.inr u)) =
          vdeg (dbl G) (Sum.inr u) + (∅ : Finset (OddIdx G × Fin 8)).card :=
        vdeg_attachP_inl (dbl G) WGadget (fun (q : Fin 8) => q = 0 ∨ q = 1) (evenW G)
          (Sum.inr u) _ (by
            rintro ⟨i, x⟩
            constructor
            · intro h
              exact absurd h (by simp)
            · rintro ⟨-, hw⟩
              exfalso
              have hw' : evenW G i x = Sum.inr u := hw
              unfold evenW at hw'
              split_ifs at hw' with hx
              · cases hw'
              · have hi : i.1 = u := Sum.inr.inj hw'
                have h2 : vdeg G i.1 % 2 = 1 := i.2
                rw [hi] at h2
                exact hu h2)
      rw [Finset.card_empty] at h
      constructor <;> omega
  · have hW := vdeg_wGadget x
    by_cases hx : x = 0 ∨ x = 1
    · have h : vdeg (evenFix G) (Sum.inr (i, x)) =
          ({evenW G i x} : Finset (V ⊕ V)).card + vdeg WGadget x :=
        vdeg_attachP_inr (dbl G) WGadget (fun (q : Fin 8) => q = 0 ∨ q = 1) (evenW G) i x
          {evenW G i x}
          (fun (v : V ⊕ V) => ⟨fun hv => ⟨hx, (Finset.mem_singleton.mp hv).symm⟩,
            fun hv => Finset.mem_singleton.mpr hv.2.symm⟩)
      have hp := wDegPort x hx
      rw [Finset.card_singleton] at h
      constructor <;> omega
    · have h : vdeg (evenFix G) (Sum.inr (i, x)) =
          (∅ : Finset (V ⊕ V)).card + vdeg WGadget x :=
        vdeg_attachP_inr (dbl G) WGadget (fun (q : Fin 8) => q = 0 ∨ q = 1) (evenW G) i x
          ∅
          (fun (v : V ⊕ V) => ⟨fun hv => absurd hv (by simp), fun hv => absurd hv.1 hx⟩)
      have hp := wDegInner x hx
      rw [Finset.card_empty] at h
      constructor <;> omega

theorem evenFix_noTriangle {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : NoTriangle G) :
    NoTriangle (evenFix G) :=
  attachP_noTriangle (dbl G) WGadget (fun (q : Fin 8) => q = 0 ∨ q = 1) (evenW G)
    (dbl_noTriangle G hG) wGadget_noTriangle (fun (x y : Fin 8) hx hy => wGadget_ports x y hx hy)

/-- `γ(evenFix G) ≤ 2 b + 2 |OddIdx G|` exactly when `γ(G) ≤ b`. -/
theorem evenFix_yes_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℕ) :
    (∃ D : Finset ((V ⊕ V) ⊕ (OddIdx G × Fin 8)), IsDominating (evenFix G) D ∧
        D.card ≤ 2 * b + 2 * Fintype.card (OddIdx G)) ↔
      ∃ B : Finset V, IsDominating G B ∧ B.card ≤ b :=
  (attachP_yes_iff (dbl G) WGadget (fun (q : Fin 8) => q = 0 ∨ q = 1) (evenW G) 2 5
    wGadget_isStrongGadget (2 * b)).trans (dbl_yes_iff G b)

/-- For `k ≥ 2`, `γ(regularize k G) ≤ b + 2 |PadIdx k G|` exactly when `γ(G) ≤ b`. -/
theorem regularize_yes_iff {V : Type*} [Fintype V] (k : ℕ) (hk : 2 ≤ k) (G : SimpleGraph V)
    (b : ℕ) :
    (∃ D : Finset (V ⊕ (PadIdx k G × HV k)), IsDominating (regularize k G) D ∧
        D.card ≤ b + 2 * Fintype.card (PadIdx k G)) ↔
      ∃ B : Finset V, IsDominating G B ∧ B.card ≤ b :=
  attach_yes_iff G (HGadget k) (hPort k) (fun (s : PadIdx k G) => s.1) _ _
    (hGadget_isGadget k hk) b

/-- The combined reduction for even `k ≥ 4`. Let `G` be any graph in which every vertex has at
most `k` neighbours. Then `regularize k (evenFix (subdivide G))` is `k`-regular and
triangle-free, and for every `b`, `γ(G) ≤ b` exactly when its domination number is at most
`2 (b + |DartOf G|)` plus twice the number of attached gadgets. -/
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
  have hle' : ∀ q : V ⊕ (DartOf G × Fin 3), vdeg (subdivide G) q ≤ k := by
    intro q
    rcases q with u | ⟨d, j⟩
    · exact le_trans (vdeg_subdivide_inl G u) (hle u)
    · exact le_trans (vdeg_subdivide_inr G d j) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro q
    exact vdeg_regularize k (by omega) (evenFix (subdivide G))
      (fun v => by
        have h := (vdeg_evenFix (subdivide G) k hk4 heven hle' v).1
        omega)
      (fun v => (vdeg_evenFix (subdivide G) k hk4 heven hle' v).2) q
  · exact regularize_noTriangle k (evenFix (subdivide G))
      (evenFix_noTriangle (subdivide G) (subdivide_noTriangle G))
  · intro b
    exact ((regularize_yes_iff k (by omega) (evenFix (subdivide G))
      (2 * (b + Fintype.card (DartOf G)) + 2 * Fintype.card (OddIdx (subdivide G)))).trans
      (evenFix_yes_iff (subdivide G) (b + Fintype.card (DartOf G)))).trans
      (subdivide_yes_iff G b)

end Vega
