module

public import Mathlib
public import Vega.Basic
public import Vega.Roots
public import Vega.Twins

@[expose] public section

/-!
# Treewidth of a graph with a feedback vertex set (Lemma `lem:tw`)

The width of an elimination ordering is the largest number of neighbours that a vertex has when
it is eliminated, the neighbours of an eliminated vertex being made pairwise adjacent. The
treewidth of a graph is the least width of an elimination ordering (Bodlaender, *A partial
`k`-arboretum of graphs with bounded treewidth*, Theoretical Computer Science 209 (1998)); the
characterization by tree decompositions is not formalized here.

* `eliminate A S v`: the graph `S` on the vertices of `A` after the elimination of `v`;
* `ElimOK k A S`: the vertices of `A` can be eliminated one by one, each with at most `k`
  neighbours among the vertices of `A` still present;
* `elim_small`: a graph on at most `k + 1` vertices satisfies `ElimOK k`;
* `elim_forest`: if `S - X` is a forest, the vertices outside `X` are eliminated first, each with at
  most one neighbour outside `X` and at most `|X|` neighbours in `X`, and the vertices of `X` last;
* `treewidth_of_forestOutside`: a feedback vertex set `X` of `G` gives an elimination ordering of
  width at most `|X| + 1`.
-/

namespace Vega

/-- The graph `S` on the vertices of `A` after the elimination of `v`: `v` is deleted and its
neighbours in `A` become pairwise adjacent. -/
def eliminate {U : Type*} [DecidableEq U] (A : Finset U) (S : SimpleGraph U) (v : U) :
    SimpleGraph U :=
  SimpleGraph.fromRel (fun a b => a ∈ A.erase v ∧ b ∈ A.erase v ∧
    (S.Adj a b ∨ (S.Adj v a ∧ S.Adj v b)))

/-- The vertices of `A` can be eliminated one by one, each with at most `k` neighbours among the
vertices of `A` still present. -/
inductive ElimOK {U : Type*} [DecidableEq U] (k : ℕ) : Finset U → SimpleGraph U → Prop
  /-- No vertex is left to eliminate. -/
  | empty (S : SimpleGraph U) : ElimOK k ∅ S
  /-- Eliminate a vertex of `A` that has at most `k` neighbours in `A`, then eliminate the rest. -/
  | step (A : Finset U) (S : SimpleGraph U) (v : U) (hv : v ∈ A) (N : Finset U)
      (hN : ∀ a ∈ A, S.Adj v a → a ∈ N) (hk : N.card ≤ k)
      (h : ElimOK k (A.erase v) (eliminate A S v)) : ElimOK k A S

/-- A graph on at most `k + 1` vertices has an elimination ordering of width at most `k`. -/
theorem elim_small {U : Type*} [DecidableEq U] (k : ℕ) :
    ∀ (n : ℕ) (A : Finset U) (S : SimpleGraph U), A.card = n → n ≤ k + 1 → ElimOK k A S := by
  intro n
  induction n with
  | zero =>
    intro A S hA _
    rw [Finset.card_eq_zero] at hA
    rw [hA]
    exact ElimOK.empty S
  | succ n ih =>
    intro A S hA hn
    have hne : A.Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨v, hv⟩ := hne
    have hc : (A.erase v).card = n := by
      rw [Finset.card_erase_of_mem hv]
      omega
    refine ElimOK.step A S v hv (A.erase v) ?_ ?_ ?_
    · intro a ha hadj
      exact Finset.mem_erase.2 ⟨(S.ne_of_adj hadj).symm, ha⟩
    · omega
    · exact ih _ _ hc (by omega)

/-- A set inducing a forest in `S - X` induces a forest. -/
theorem forestOn_of_outside {U : Type*} (S : SimpleGraph U) (X B : Finset U)
    (hB : ∀ v ∈ B, v ∉ X) (h : ForestOutside S X) : ForestOn S B := by
  let f : S.induce (B : Set U) →g S.induce {v | v ∉ X} :=
    { toFun := fun v => ⟨v.1, hB v.1 (Finset.mem_coe.1 v.2)⟩
      map_rel' := fun hr => hr }
  exact SimpleGraph.IsAcyclic.comap f (fun a b hab => Subtype.ext (Subtype.mk.inj hab)) h

/-- Eliminating a vertex outside `X` with at most one neighbour outside `X` keeps `S - X` a
forest. -/
theorem forestOutside_eliminate {U : Type*} [DecidableEq U] (X A : Finset U)
    (S : SimpleGraph U) (v : U)
    (hleaf : ∀ a ∈ A, a ∉ X → ∀ b ∈ A, b ∉ X → S.Adj v a → S.Adj v b → a = b)
    (h : ForestOutside S X) : ForestOutside (eliminate A S v) X := by
  have hadj : ∀ a b : U, a ∉ X → b ∉ X → (eliminate A S v).Adj a b → S.Adj a b := by
    intro a b ha hb hab
    rw [eliminate, SimpleGraph.fromRel_adj] at hab
    obtain ⟨hne, hr⟩ := hab
    rcases hr with ⟨haA, hbA, h1⟩ | ⟨hbA, haA, h1⟩
    · rcases h1 with h1 | ⟨h2, h3⟩
      · exact h1
      · exact absurd (hleaf a (Finset.mem_of_mem_erase haA) ha b (Finset.mem_of_mem_erase hbA)
          hb h2 h3) hne
    · rcases h1 with h1 | ⟨h2, h3⟩
      · exact h1.symm
      · exact absurd (hleaf a (Finset.mem_of_mem_erase haA) ha b (Finset.mem_of_mem_erase hbA)
          hb h3 h2) hne
  let f : (eliminate A S v).induce {v | v ∉ X} →g S.induce {v | v ∉ X} :=
    { toFun := fun x => x
      map_rel' := fun {a b} hr => hadj a.1 b.1 a.2 b.2 hr }
  exact SimpleGraph.IsAcyclic.comap f (fun a b hab => hab) h

/-- The vertices outside `X` are eliminated first, with at most `|X| + 1` neighbours each, then the
vertices of `X`. -/
theorem elim_forest {U : Type*} [DecidableEq U] (X : Finset U) :
    ∀ (n : ℕ) (A : Finset U) (S : SimpleGraph U), (A.filter (fun a => a ∉ X)).card = n →
      ForestOutside S X → ElimOK (X.card + 1) A S := by
  intro n
  induction n with
  | zero =>
    intro A S hA _
    have hAX : A ⊆ X := by
      intro a ha
      have h0 := Finset.card_eq_zero.1 hA
      by_contra hax
      have : a ∈ A.filter (fun a => a ∉ X) := Finset.mem_filter.2 ⟨ha, hax⟩
      rw [h0] at this
      simp at this
    have hle : A.card ≤ X.card := Finset.card_le_card hAX
    exact elim_small (X.card + 1) A.card A S rfl (by omega)
  | succ n ih =>
    intro A S hA hS
    have hne : (A.filter (fun a => a ∉ X)).Nonempty := by
      rw [← Finset.card_pos]
      omega
    have hforest : ForestOn S (A.filter (fun a => a ∉ X)) :=
      forestOn_of_outside S X _ (fun v hv => (Finset.mem_filter.1 hv).2) hS
    obtain ⟨v, hvB, hleafB⟩ := exists_leaf S _ hforest hne
    have hvA : v ∈ A := (Finset.mem_filter.1 hvB).1
    have hleaf : ∀ a ∈ A, a ∉ X → ∀ b ∈ A, b ∉ X → S.Adj v a → S.Adj v b → a = b :=
      fun a haA haX b hbA hbX => hleafB a (Finset.mem_filter.2 ⟨haA, haX⟩) b
        (Finset.mem_filter.2 ⟨hbA, hbX⟩)
    have hAX : (A.filter (fun a => a ∈ X)).card ≤ X.card :=
      Finset.card_le_card (fun a ha => (Finset.mem_filter.1 ha).2)
    have hcard : ((A.erase v).filter (fun a => a ∉ X)).card = n := by
      rw [Finset.filter_erase, Finset.card_erase_of_mem hvB]
      omega
    have hnext : ForestOutside (eliminate A S v) X :=
      forestOutside_eliminate X A S v hleaf hS
    by_cases hex : ∃ u ∈ A, u ∉ X ∧ S.Adj v u
    · obtain ⟨u, huA, huX, hvu⟩ := hex
      refine ElimOK.step A S v hvA (insert u (A.filter (fun a => a ∈ X))) ?_ ?_
        (ih _ _ hcard hnext)
      · intro a haA hadj
        by_cases haX : a ∈ X
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨haA, haX⟩)
        · rw [hleaf a haA haX u huA huX hadj hvu]
          exact Finset.mem_insert_self _ _
      · exact le_trans (Finset.card_insert_le _ _) (by omega)
    · refine ElimOK.step A S v hvA (A.filter (fun a => a ∈ X)) ?_ ?_ (ih _ _ hcard hnext)
      · intro a haA hadj
        by_cases haX : a ∈ X
        · exact Finset.mem_filter.2 ⟨haA, haX⟩
        · exact (hex ⟨a, haA, haX, hadj⟩).elim
      · omega

/-- Lemma `lem:tw`: a feedback vertex set `X` of `G` gives an elimination ordering of width at most
`|X| + 1`. -/
theorem treewidth_of_forestOutside {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (h : ForestOutside G X) :
    ElimOK (X.card + 1) Finset.univ G :=
  elim_forest X _ Finset.univ G rfl h

end Vega
