module

public import Mathlib
public import Vega.TreeDP
public import Vega.Costs

@[expose] public section

/-!
# Existence of the rooted forest of `G - X`

For a finite graph in which `G - X` is acyclic there is a rooted forest `F` with `IsRooted G X F`.
The forest is built by removing a vertex with at most one neighbour (it exists in a finite acyclic
graph because the graph has at most `n - 1` edges) and attaching it back under its neighbour.
-/

namespace Vega

namespace RF

/-- Attach the vertex `v` as a first child of the vertex `w`. -/
def attach {V : Type*} [DecidableEq V] : RF V → V → V → RF V
  | .nil, _, _ => .nil
  | .cons r cs rest, w, v =>
      if r = w then .cons r (.cons v .nil cs) (attach rest w v)
      else .cons r (attach cs w v) (attach rest w v)

/-- The empty rooted forest has no vertices. -/
theorem verts_nil {V : Type*} [DecidableEq V] : (RF.nil : RF V).verts = ∅ := rfl

/-- The vertices of `cons r cs rest` are `r`, those of `cs` and those of `rest`. -/
theorem verts_cons {V : Type*} [DecidableEq V] (r : V) (cs rest : RF V) :
    (RF.cons r cs rest).verts = insert r (cs.verts ∪ rest.verts) := rfl

/-- `cons r cs rest` has distinct vertices exactly when `r` is in neither `cs` nor `rest`, these two are disjoint and both have distinct vertices. -/
theorem distinct_cons {V : Type*} [DecidableEq V] (r : V) (cs rest : RF V) :
    (RF.cons r cs rest).Distinct ↔ (r ∉ cs.verts ∧ r ∉ rest.verts ∧
      Disjoint cs.verts rest.verts ∧ cs.Distinct ∧ rest.Distinct) := Iff.rfl

/-- In `cons r cs rest`, `a` is the parent of `b` when `a = r` and `b` is a root of `cs`, or in `cs`, or in `rest`. -/
theorem par_cons {V : Type*} [DecidableEq V] (r : V) (cs rest : RF V) (a b : V) :
    (RF.cons r cs rest).Par a b ↔
      ((a = r ∧ b ∈ cs.roots) ∨ cs.Par a b ∨ rest.Par a b) := Iff.rfl

/-- The empty rooted forest has no parent pairs. -/
theorem par_nil {V : Type*} [DecidableEq V] (a b : V) : ¬ (RF.nil : RF V).Par a b := fun h => h

/-- The empty rooted forest has no roots. -/
theorem roots_nil {V : Type*} [DecidableEq V] : (RF.nil : RF V).roots = ∅ := rfl

/-- The roots of `cons r cs rest` are `r` and the roots of `rest`. -/
theorem roots_cons {V : Type*} [DecidableEq V] (r : V) (cs rest : RF V) :
    (RF.cons r cs rest).roots = insert r rest.roots := rfl

/-- `attach` at the root `w` puts `v` as first child of `w`. -/
theorem attach_cons_eq {V : Type*} [DecidableEq V] (r w v : V) (cs rest : RF V) (h : r = w) :
    attach (RF.cons r cs rest) w v = RF.cons r (RF.cons v RF.nil cs) (attach rest w v) := by
  simp only [attach, h, ↓reduceIte]

/-- `attach` below a root other than `w` recurses into its children and into the remaining trees. -/
theorem attach_cons_ne {V : Type*} [DecidableEq V] (r w v : V) (cs rest : RF V) (h : r ≠ w) :
    attach (RF.cons r cs rest) w v = RF.cons r (attach cs w v) (attach rest w v) := by
  simp only [attach, h, ↓reduceIte]

/-- Attaching does not change the roots. -/
theorem roots_attach {V : Type*} [DecidableEq V] (F : RF V) (w v : V) :
    (attach F w v).roots = F.roots := by
  induction F with
  | nil => rfl
  | cons r cs rest _ ih2 =>
      by_cases h : r = w
      · rw [attach_cons_eq r w v cs rest h, roots_cons, roots_cons, ih2]
      · rw [attach_cons_ne r w v cs rest h, roots_cons, roots_cons, ih2]

/-- Attaching under a vertex that does not occur does nothing. -/
theorem attach_of_not_mem {V : Type*} [DecidableEq V] (F : RF V) (w v : V)
    (h : w ∉ F.verts) : attach F w v = F := by
  induction F with
  | nil => rfl
  | cons r cs rest ih1 ih2 =>
      rw [verts_cons, Finset.mem_insert, Finset.mem_union] at h
      push Not at h
      obtain ⟨hr, hcs, hrest⟩ := h
      rw [attach_cons_ne r w v cs rest (fun e => hr e.symm), ih1 hcs, ih2 hrest]

/-- The conclusion of `attach_spec`. -/
def AttachSpec {V : Type*} [DecidableEq V] (w v : V) (F : RF V) : Prop :=
  (attach F w v).verts = insert v F.verts ∧ (attach F w v).Distinct ∧
    ∀ a b, (attach F w v).Par a b ↔ (F.Par a b ∨ (a = w ∧ b = v))

/-- Rearrangement of vertex sets, first case of `attach_spec`. -/
theorem set_eq_a {V : Type*} [DecidableEq V] (r v : V) (A B : Finset V) :
    insert r (insert v A ∪ B) = insert v (insert r (A ∪ B)) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_union]
  tauto

/-- Rearrangement of vertex sets, second case of `attach_spec`. -/
theorem set_eq_b {V : Type*} [DecidableEq V] (r v : V) (A B : Finset V) :
    insert r (A ∪ insert v B) = insert v (insert r (A ∪ B)) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_union]
  tauto

/-- Rearrangement of vertex sets, case of `attach_spec` at a root. -/
theorem set_eq_c {V : Type*} [DecidableEq V] (r v : V) (A B : Finset V) :
    insert r (insert v (∅ ∪ A) ∪ B) = insert v (insert r (A ∪ B)) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_union, Finset.notMem_empty]
  tauto

/-- Rearrangement of a disjunction, first case of `attach_spec`. -/
theorem aux_a (A P Q R : Prop) : (A ∨ (P ∨ Q) ∨ R) ↔ ((A ∨ P ∨ R) ∨ Q) := by tauto

/-- Rearrangement of a disjunction, second case of `attach_spec`. -/
theorem aux_b (A P Q R : Prop) : (A ∨ P ∨ (R ∨ Q)) ↔ ((A ∨ P ∨ R) ∨ Q) := by tauto

/-- Attaching `v` as first child of the root `r` adds the pair `(r, v)` to the parent relation. -/
theorem par_eq_case {V : Type*} [DecidableEq V] (r v : V) (cs rest : RF V) (a b : V) :
    (RF.cons r (RF.cons v RF.nil cs) rest).Par a b ↔
      ((RF.cons r cs rest).Par a b ∨ (a = r ∧ b = v)) := by
  simp only [par_cons, roots_cons, roots_nil, Finset.mem_insert, Finset.notMem_empty, par_nil,
    and_false, false_or]
  tauto

/-- `attach_spec` when the root of the first tree is `w`. -/
theorem attach_spec_eq {V : Type*} [DecidableEq V] (r w v : V) (cs rest : RF V) (hrw : r = w)
    (hrcs : r ∉ cs.verts) (hrrest : r ∉ rest.verts) (hdisj : Disjoint cs.verts rest.verts)
    (hDcs : cs.Distinct) (hDrest : rest.Distinct) (hvr : v ≠ r) (hvcs : v ∉ cs.verts)
    (hvrest : v ∉ rest.verts) : AttachSpec w v (RF.cons r cs rest) := by
  have hwrest : w ∉ rest.verts := by rw [← hrw]; exact hrrest
  have hat : attach rest w v = rest := attach_of_not_mem rest w v hwrest
  unfold AttachSpec
  rw [attach_cons_eq r w v cs rest hrw, hat]
  refine ⟨?_, ?_, ?_⟩
  · simp only [verts_cons, verts_nil]
    exact set_eq_c r v _ _
  · rw [distinct_cons]
    refine ⟨?_, hrrest, ?_, ?_, hDrest⟩
    · rw [verts_cons, verts_nil, Finset.mem_insert, Finset.mem_union]
      rintro (h | h | h)
      · exact hvr h.symm
      · exact Finset.notMem_empty r h
      · exact hrcs h
    · rw [Finset.disjoint_left]
      intro x hx hxr
      rw [verts_cons, verts_nil, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with hx | hx | hx
      · exact hvrest (hx ▸ hxr)
      · exact Finset.notMem_empty x hx
      · exact (Finset.disjoint_left.1 hdisj) hx hxr
    · rw [distinct_cons]
      refine ⟨?_, hvcs, ?_, trivial, hDcs⟩
      · rw [verts_nil]; exact Finset.notMem_empty v
      · rw [verts_nil]; exact Finset.disjoint_empty_left _
  · intro a b
    rw [← hrw]
    exact par_eq_case r v cs rest a b

/-- `attach_spec` when `w` is a vertex of the children of the first tree. -/
theorem attach_spec_cs {V : Type*} [DecidableEq V] (r w v : V) (cs rest : RF V) (hrw : r ≠ w)
    (hwc : w ∈ cs.verts)
    (hrcs : r ∉ cs.verts) (hrrest : r ∉ rest.verts) (hdisj : Disjoint cs.verts rest.verts)
    (hDrest : rest.Distinct) (hvr : v ≠ r)
    (hvrest : v ∉ rest.verts) (ih : AttachSpec w v cs) : AttachSpec w v (RF.cons r cs rest) := by
  have hwrest : w ∉ rest.verts := fun h => (Finset.disjoint_left.1 hdisj) hwc h
  have hat : attach rest w v = rest := attach_of_not_mem rest w v hwrest
  obtain ⟨hv1, hD1, hP1⟩ := ih
  unfold AttachSpec
  rw [attach_cons_ne r w v cs rest hrw, hat]
  refine ⟨?_, ?_, ?_⟩
  · rw [verts_cons, hv1, verts_cons]
    exact set_eq_a r v _ _
  · rw [distinct_cons]
    refine ⟨?_, hrrest, ?_, hD1, hDrest⟩
    · rw [hv1, Finset.mem_insert]
      rintro (h | h)
      · exact hvr h.symm
      · exact hrcs h
    · rw [Finset.disjoint_left]
      intro x hx hxr
      rw [hv1, Finset.mem_insert] at hx
      rcases hx with hx | hx
      · exact hvrest (hx ▸ hxr)
      · exact (Finset.disjoint_left.1 hdisj) hx hxr
  · intro a b
    simp only [par_cons, roots_attach, hP1]
    exact aux_a _ _ _ _

/-- `attach_spec` when `w` is a vertex of the remaining trees. -/
theorem attach_spec_rest {V : Type*} [DecidableEq V] (r w v : V) (cs rest : RF V) (hrw : r ≠ w)
    (hwr : w ∈ rest.verts)
    (hrcs : r ∉ cs.verts) (hrrest : r ∉ rest.verts) (hdisj : Disjoint cs.verts rest.verts)
    (hDcs : cs.Distinct) (hvr : v ≠ r) (hvcs : v ∉ cs.verts)
    (ih : AttachSpec w v rest) :
    AttachSpec w v (RF.cons r cs rest) := by
  have hwcs : w ∉ cs.verts := fun h => (Finset.disjoint_left.1 hdisj) h hwr
  have hat : attach cs w v = cs := attach_of_not_mem cs w v hwcs
  obtain ⟨hv2, hD2, hP2⟩ := ih
  unfold AttachSpec
  rw [attach_cons_ne r w v cs rest hrw, hat]
  refine ⟨?_, ?_, ?_⟩
  · rw [verts_cons, hv2, verts_cons]
    exact set_eq_b r v _ _
  · rw [distinct_cons]
    refine ⟨hrcs, ?_, ?_, hDcs, hD2⟩
    · rw [hv2, Finset.mem_insert]
      rintro (h | h)
      · exact hvr h.symm
      · exact hrrest h
    · rw [Finset.disjoint_right]
      intro x hx hxc
      rw [hv2, Finset.mem_insert] at hx
      rcases hx with hx | hx
      · exact hvcs (hx ▸ hxc)
      · exact (Finset.disjoint_left.1 hdisj) hxc hx
  · intro a b
    simp only [par_cons, hP2]
    exact aux_b _ _ _ _

/-- Attaching a new vertex `v` under an existing vertex `w`: the vertices, the distinctness and
the parent relation. -/
theorem attach_spec {V : Type*} [DecidableEq V] (w v : V) (F : RF V) :
    F.Distinct → v ∉ F.verts → w ∈ F.verts → AttachSpec w v F := by
  induction F with
  | nil =>
      intro _ _ hw
      rw [verts_nil] at hw
      exact absurd hw (Finset.notMem_empty w)
  | cons r cs rest ih1 ih2 =>
      intro hD hv hw
      obtain ⟨hrcs, hrrest, hdisj, hDcs, hDrest⟩ := (distinct_cons r cs rest).1 hD
      rw [verts_cons, Finset.mem_insert, Finset.mem_union] at hv
      push Not at hv
      obtain ⟨hvr, hvcs, hvrest⟩ := hv
      by_cases hrw : r = w
      · exact attach_spec_eq r w v cs rest hrw hrcs hrrest hdisj hDcs hDrest hvr hvcs hvrest
      · rw [verts_cons, Finset.mem_insert, Finset.mem_union] at hw
        rcases hw with h | h | h
        · exact absurd h.symm hrw
        · exact attach_spec_cs r w v cs rest hrw h hrcs hrrest hdisj hDrest hvr hvrest
            (ih1 hDcs hvcs h)
        · exact attach_spec_rest r w v cs rest hrw h hrcs hrrest hdisj hDcs hvr hvcs
            (ih2 hDrest hvrest h)

end RF

/-- A finite acyclic graph on a nonempty vertex type has at most `n - 1` edges: it is contained
in a maximal acyclic graph, which is connected, hence a tree. -/
theorem acyclic_edges_lt {W : Type*} [Fintype W] [Nonempty W]
    (K : SimpleGraph W) (h : K.IsAcyclic) : K.edgeSet.ncard + 1 ≤ Fintype.card W := by
  classical
  have hfin : Finite (SimpleGraph W) :=
    Finite.of_injective (fun G : SimpleGraph W => G.Adj) (fun a b hab => SimpleGraph.ext hab)
  obtain ⟨H, hHmem, hmax⟩ := Set.exists_max_image {H : SimpleGraph W | K ≤ H ∧ H.IsAcyclic}
    (fun H => H.edgeSet.ncard) (Set.toFinite _) ⟨K, le_refl K, h⟩
  obtain ⟨hKH, hHac⟩ := hHmem
  have hpre : H.Preconnected := by
    intro u v
    by_contra hnr
    have hacyc := SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hnr hHac
    have hle : H ≤ H ⊔ SimpleGraph.edge u v := le_sup_left
    have hmem : (H ⊔ SimpleGraph.edge u v) ∈ {H : SimpleGraph W | K ≤ H ∧ H.IsAcyclic} :=
      ⟨le_trans hKH hle, hacyc⟩
    have h1 := hmax _ hmem
    have hne : u ≠ v := by
      intro e
      subst e
      exact hnr (SimpleGraph.Reachable.refl u)
    have hss : H.edgeSet ⊂ (H ⊔ SimpleGraph.edge u v).edgeSet := by
      refine ⟨SimpleGraph.edgeSet_mono hle, ?_⟩
      intro hsup
      have hin : s(u, v) ∈ (H ⊔ SimpleGraph.edge u v).edgeSet := by
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
        exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      have h2 := hsup hin
      rw [SimpleGraph.mem_edgeSet] at h2
      exact hnr h2.reachable
    have h3 := Set.ncard_lt_ncard hss (Set.toFinite _)
    omega
  have hconn : H.Connected := { preconnected := hpre }
  have htree : H.IsTree := ⟨hconn, hHac⟩
  have : Fintype H.edgeSet := Fintype.ofFinite _
  have hc := htree.card_edgeFinset
  have hcard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hKle : K.edgeSet.ncard ≤ H.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hKH) (Set.toFinite _)
  omega

/-- A finite acyclic graph on a nonempty vertex type has a vertex of degree at most one. -/
theorem exists_degree_le_one {W : Type*} [Fintype W] [Nonempty W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (h : K.IsAcyclic) :
    ∃ x, K.degree x ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have hsum : 2 * Fintype.card W ≤ ∑ x, K.degree x := by
    calc 2 * Fintype.card W = ∑ _x : W, 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ x, K.degree x := Finset.sum_le_sum (fun x _ => hcon x)
  rw [K.sum_degrees_eq_twice_card_edges] at hsum
  have hb := acyclic_edges_lt K h
  have hc : K.edgeSet.ncard = K.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hc] at hb
  omega

/-- `S` induces a forest. -/
def ForestOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).IsAcyclic

/-- A subset of a forest induces a forest. -/
theorem forestOn_subset {V : Type*} (G : SimpleGraph V) (S T : Finset V)
    (h : ForestOn G S) (hTS : T ⊆ S) : ForestOn G T := by
  let f : G.induce (T : Set V) →g G.induce (S : Set V) :=
    { toFun := fun v => ⟨v.1, hTS v.2⟩
      map_rel' := fun hr => hr }
  exact SimpleGraph.IsAcyclic.comap f (fun a b hab => Subtype.ext (Subtype.mk.inj hab)) h

/-- A nonempty vertex set inducing a forest has a vertex with at most one neighbour in it. -/
theorem exists_leaf {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (h : ForestOn G S) (hne : S.Nonempty) :
    ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a = b := by
  classical
  have : Fintype (S : Set V) := Fintype.ofFinite _
  have : Nonempty (S : Set V) := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hx⟩⟩
  obtain ⟨x, hx⟩ := exists_degree_le_one (G.induce (S : Set V)) h
  refine ⟨x.1, x.2, ?_⟩
  intro a ha b hb hva hvb
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one] at hx
  have h1 : (⟨a, ha⟩ : (S : Set V)) ∈ (G.induce (S : Set V)).neighborFinset x :=
    (SimpleGraph.mem_neighborFinset _ _ _).2 hva
  have h2 : (⟨b, hb⟩ : (S : Set V)) ∈ (G.induce (S : Set V)).neighborFinset x :=
    (SimpleGraph.mem_neighborFinset _ _ _).2 hvb
  exact congrArg Subtype.val (hx _ h1 _ h2)

/-- Every finite vertex set inducing a forest is the vertex set of a rooted forest whose parent
relation joins adjacent vertices and covers all edges inside the set. -/
theorem exists_rooted_on {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → ForestOn G S →
      ∃ F : RF V, F.Distinct ∧ (∀ v, v ∈ F.verts ↔ v ∈ S) ∧ (∀ u v, F.Par u v → G.Adj u v) ∧
        (∀ u v, G.Adj u v → u ∈ S → v ∈ S → F.Par u v ∨ F.Par v u) := by
  intro n
  induction n with
  | zero =>
      intro S hS _
      have hS0 : S = ∅ := Finset.card_eq_zero.1 hS
      subst hS0
      refine ⟨RF.nil, trivial, ?_, ?_, ?_⟩
      · intro v
        simp [RF.verts]
      · intro u v h
        exact False.elim (by simp [RF.Par] at h)
      · intro u v _ hu
        exact False.elim (by simp at hu)
  | succ n ih =>
      intro S hS hf
      have hne : S.Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨v, hvS, hleaf⟩ := exists_leaf G S hf hne
      have hcard : (S.erase v).card = n := by
        rw [Finset.card_erase_of_mem hvS]; omega
      have hf' : ForestOn G (S.erase v) := forestOn_subset G S _ hf (Finset.erase_subset v S)
      obtain ⟨F', hD, hmem, hpar, hadj⟩ := ih (S.erase v) hcard hf'
      have hvn : v ∉ F'.verts := by
        rw [hmem]; exact Finset.notMem_erase v S
      have hins : insert v (S.erase v) = S := Finset.insert_erase hvS
      by_cases hex : ∃ w ∈ S.erase v, G.Adj v w
      · obtain ⟨w, hwS, hvw⟩ := hex
        have hwF : w ∈ F'.verts := (hmem w).2 hwS
        obtain ⟨hv1, hD1, hP1⟩ := RF.attach_spec w v F' hD hvn hwF
        have hwS' : w ∈ S := Finset.mem_of_mem_erase hwS
        have huniq : ∀ a ∈ S.erase v, G.Adj v a → a = w := fun a ha hva =>
          hleaf a (Finset.mem_of_mem_erase ha) w hwS' hva hvw
        refine ⟨RF.attach F' w v, hD1, ?_, ?_, ?_⟩
        · intro x
          rw [hv1, Finset.mem_insert, hmem, ← Finset.mem_insert, hins]
        · intro a b hab
          rw [hP1] at hab
          rcases hab with hab | ⟨rfl, rfl⟩
          · exact hpar a b hab
          · exact hvw.symm
        · intro a b hab ha hb
          by_cases hav : a = v
          · subst hav
            by_cases hbv : b = a
            · subst hbv; exact absurd rfl (G.ne_of_adj hab)
            · have hbS : b ∈ S.erase a := Finset.mem_erase.2 ⟨hbv, hb⟩
              have := huniq b hbS hab
              subst this
              right
              rw [hP1]; right; exact ⟨rfl, rfl⟩
          · by_cases hbv : b = v
            · subst hbv
              have haS : a ∈ S.erase b := Finset.mem_erase.2 ⟨hav, ha⟩
              have := huniq a haS hab.symm
              subst this
              left
              rw [hP1]; right; exact ⟨rfl, rfl⟩
            · have haS : a ∈ S.erase v := Finset.mem_erase.2 ⟨hav, ha⟩
              have hbS : b ∈ S.erase v := Finset.mem_erase.2 ⟨hbv, hb⟩
              rcases hadj a b hab haS hbS with h | h
              · left; rw [hP1]; exact Or.inl h
              · right; rw [hP1]; exact Or.inl h
      · push Not at hex
        refine ⟨RF.cons v RF.nil F', ?_, ?_, ?_, ?_⟩
        · rw [RF.distinct_cons, RF.verts_nil]
          exact ⟨Finset.notMem_empty v, hvn, Finset.disjoint_empty_left _, trivial, hD⟩
        · intro x
          rw [RF.verts_cons, RF.verts_nil, Finset.empty_union, Finset.mem_insert, hmem,
            ← Finset.mem_insert, hins]
        · intro a b hab
          rw [RF.par_cons] at hab
          rcases hab with ⟨_, hb⟩ | hab | hab
          · rw [RF.roots_nil] at hb; exact absurd hb (Finset.notMem_empty b)
          · exact absurd hab (RF.par_nil a b)
          · exact hpar a b hab
        · intro a b hab ha hb
          by_cases hav : a = v
          · subst hav
            by_cases hbv : b = a
            · subst hbv; exact absurd rfl (G.ne_of_adj hab)
            · exact absurd hab (hex b (Finset.mem_erase.2 ⟨hbv, hb⟩))
          · by_cases hbv : b = v
            · subst hbv
              exact absurd hab.symm (hex a (Finset.mem_erase.2 ⟨hav, ha⟩))
            · have haS : a ∈ S.erase v := Finset.mem_erase.2 ⟨hav, ha⟩
              have hbS : b ∈ S.erase v := Finset.mem_erase.2 ⟨hbv, hb⟩
              rcases hadj a b hab haS hbS with h | h
              · left
                rw [RF.par_cons]
                exact Or.inr (Or.inr h)
              · right
                rw [RF.par_cons]
                exact Or.inr (Or.inr h)

/-- If `G - X` is acyclic, there is a rooted forest of `G - X`. -/
theorem exists_rooted {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (h : ForestOutside G X) :
    ∃ F : RF V, IsRooted G X F := by
  classical
  let S : Finset V := Finset.univ.filter (fun v => v ∉ X)
  have hS : (S : Set V) = {v | v ∉ X} := by
    ext v
    simp [S]
  have hf : ForestOn G S := by
    unfold ForestOn
    rw [hS]
    exact h
  obtain ⟨F, hD, hmem, hpar, hadj⟩ := exists_rooted_on G S.card S rfl hf
  refine ⟨F, hD, ?_, hpar, ?_⟩
  · intro v
    rw [hmem]
    simp [S]
  · intro u v huv hu hv
    exact hadj u v huv (by simp [S, hu]) (by simp [S, hv])

/-- The dynamic program for a graph with `G - X` acyclic: it needs no given rooted forest. -/
theorem dp_minimum_forest {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (X I : Finset V) (hX : ForestOutside G X) (near : V → Bool)
    (hnear : ∀ v, near v = true ↔ ∃ x ∈ I, G.Adj x v) :
    ∃ F : RF V, ∃ k, (agg near F).2.2.1 = some k ∧
      (∃ D, IsMinForestPart G X I D ∧ D.card = k) ∧
      ∀ D', ForestPart G X I D' → k ≤ D'.card := by
  obtain ⟨F, hF⟩ := exists_rooted G X hX
  exact ⟨F, dp_minimum G X I F near hF hnear⟩

end Vega
