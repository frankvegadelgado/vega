module

public import Vega.Sqrt

@[expose] public section

/-!
# The cost of every choice on the padded graphs

On a padded graph (`IsPadded`: a modulator `X` joined to nothing outside it, and a star with centre
`c`), the minimum solution of the forest part has one vertex for every choice `I ⊆ X`, so the set
`S_I` has exactly `|I| + 1 + |P_I|` vertices (`padded_choice_card`). For `I = C ∩ X` with `C` a
dominating set the pending set is empty and the set has `|C ∩ X| + 1` vertices
(`padded_guided_card`). The output of `c0` is the minimum of these costs over the family `K`
(`padded_c0_exact`), so it is at least `r + 1` when every choice of `K` costs at least `r`
(`padded_c0_lower`); for the family of `X`, `∅` and the sets `C ∩ X` of the seeds it has `1 + min` of
`|X|` and the `|C ∩ X|` vertices (`padded_c0_seeds`). The optimum of the padded graph is `γ_X + 1`, where `γ_X` is the least size of
a subset of `X` that dominates `X` (`padded_optimum`, for `n ≥ 2|X| + 2` vertices), and the output
of `c0` lies between `γ_X + 1` and `|C ∩ X| + 1` when `C ∩ X ∈ K` (`padded_guided_sandwich`).
-/

namespace Vega

open Finset


/-- The centre alone is a solution of the forest part at every `I`. -/
theorem padded_centre_forestPart {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (I : Finset V) (hp : IsPadded G X c) :
    ForestPart G X I {c} := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [Finset.mem_singleton] at hv
    rw [hv]
    exact hp.centre_not_mem
  · intro v hv _
    rcases hp.star v hv with hvc | hadj
    · rw [hvc]
      exact Or.inl (Finset.mem_singleton_self c)
    · exact Or.inr ⟨c, Finset.mem_singleton_self c, hadj⟩

/-- A minimum solution of the forest part of a padded graph has exactly one vertex. -/
theorem padded_forestPart_card {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (I D : Finset V) (hp : IsPadded G X c)
    (hI : I ⊆ X) (h : IsMinForestPart G X I D) : D.card = 1 := by
  have h1 : D.card ≤ 1 := by simpa using h.2 {c} (padded_centre_forestPart G X c I hp)
  have hdom := h.1.2 c hp.centre_not_mem
    (fun x hx => hp.disjoint x (hI hx) c hp.centre_not_mem)
  have h2 : 1 ≤ D.card := by
    rcases hdom with h' | ⟨u, hu, _⟩
    · exact Finset.card_pos.2 ⟨c, h'⟩
    · exact Finset.card_pos.2 ⟨u, hu⟩
  omega

/-- On a padded graph the set built for the choice `I` has `|I| + 1 + |P_I|` vertices. -/
theorem padded_choice_card {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (I D P T : Finset V) (hp : IsPadded G X c)
    (h : IsChoiceOutput G X I D P T) : T.card = I.card + 1 + P.card := by
  obtain ⟨hIX, hmin, hP, hT⟩ := h
  have hD := padded_forestPart_card G X c I D hp hIX hmin
  have hDX : ∀ v ∈ D, v ∉ X := hmin.1.1
  have hPX : ∀ x ∈ P, x ∈ X ∧ x ∉ I :=
    fun x hx => ⟨((hP x).1 hx).1, ((hP x).1 hx).2.1⟩
  have h1 : Disjoint I D := Finset.disjoint_left.2 (fun a haI haD => hDX a haD (hIX haI))
  have h2 : Disjoint (I ∪ D) P := by
    rw [Finset.disjoint_left]
    intro a ha haP
    rcases Finset.mem_union.1 ha with haI | haD
    · exact (hPX a haP).2 haI
    · exact hDX a haD (hPX a haP).1
  rw [hT, Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1]
  omega

/-- For `I = C ∩ X` with `C` a dominating set, the pending set is empty and the set built has
`|C ∩ X| + 1` vertices. -/
theorem padded_guided_card {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (C D P T : Finset V) (hp : IsPadded G X c)
    (hC : IsDominating G C) (h : IsChoiceOutput G X (C ∩ X) D P T) :
    T.card = (C ∩ X).card + 1 := by
  have hPe : P = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxX, hxI, hno, _⟩ := (h.2.2.1 x).1 hx
      rcases hC x with hxC | ⟨u, huC, hadj⟩
      · exact absurd (Finset.mem_inter.2 ⟨hxC, hxX⟩) hxI
      · have huX : u ∈ X := by
          by_contra hu
          exact hp.disjoint x hxX u hu hadj.symm
        exact absurd hadj (hno u (Finset.mem_inter.2 ⟨huC, huX⟩))
    · intro hx
      exact absurd hx (by simp)
  have h1 := padded_choice_card G X c (C ∩ X) D P T hp h
  rw [hPe, Finset.card_empty] at h1
  omega

/-- On a padded graph the output of `c0` is the cheapest choice of the family: its size is
`|I| + 1 + |P_I|` for the choice `I` it keeps, and at most `|J| + 1 + |P_J|` for every choice `J`
of the family. -/
theorem padded_c0_exact {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (K : Set (Finset V)) (I D P T : Finset V)
    (hp : IsPadded G X c) (h : IsC0Output G X K I D P T) :
    T.card = I.card + 1 + P.card ∧
      ∀ J ∈ K, ∀ D' P' T', IsChoiceOutput G X J D' P' T' → T.card ≤ J.card + 1 + P'.card := by
  refine ⟨padded_choice_card G X c I D P T hp h.2.1, ?_⟩
  intro J hJ D' P' T' hout
  have h1 := h.2.2 J D' P' T' hJ hout
  have h2 := padded_choice_card G X c J D' P' T' hp hout
  omega

/-- If every choice of the family costs at least `r` (`|J| + |P_J| ≥ r`), the output of `c0` has
at least `r + 1` vertices. -/
theorem padded_c0_lower {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (K : Set (Finset V)) (I D P T : Finset V)
    (r : ℕ) (hp : IsPadded G X c) (h : IsC0Output G X K I D P T)
    (hr : ∀ J ∈ K, ∀ D' P' T', IsChoiceOutput G X J D' P' T' → r ≤ J.card + P'.card) :
    r + 1 ≤ T.card := by
  have h1 := padded_choice_card G X c I D P T hp h.2.1
  have h2 := hr I h.1 D P T h.2.1
  omega

/-- On a padded graph, when the family of `c0` is `X`, `∅` and the sets `C ∩ X` of the seeds `C`
(dominating sets), the output has `|X| + 1` or `|C ∩ X| + 1` vertices for one of the seeds, and at
most `|X| + 1` and at most `|C ∩ X| + 1` for every seed: it is `1 + min(|X|, |C ∩ X|)` over the
seeds. -/
theorem padded_c0_seeds {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (seeds : List (Finset V)) (K : Set (Finset V))
    (I D P T : Finset V) (hp : IsPadded G X c) (hseed : ∀ C ∈ seeds, IsDominating G C)
    (hK : ∀ J ∈ K, J = X ∨ J = ∅ ∨ ∃ C ∈ seeds, J = C ∩ X) (hXK : X ∈ K)
    (hCK : ∀ C ∈ seeds, C ∩ X ∈ K) (h : IsC0Output G X K I D P T) :
    (T.card = X.card + 1 ∨ ∃ C ∈ seeds, T.card = (C ∩ X).card + 1) ∧
      T.card ≤ X.card + 1 ∧ ∀ C ∈ seeds, T.card ≤ (C ∩ X).card + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rcases hK I h.1 with hI | hI | ⟨C, hC, hI⟩
    · exact Or.inl (padded_c0_card G X c I D P T hp (Or.inl hI) h.2.1)
    · exact Or.inl (padded_c0_card G X c I D P T hp (Or.inr hI) h.2.1)
    · have h' : IsChoiceOutput G X (C ∩ X) D P T := by
        rw [← hI]
        exact h.2.1
      exact Or.inr ⟨C, hC, padded_guided_card G X c C D P T hp (hseed C hC) h'⟩
  · obtain ⟨D', P', T', hout⟩ := exists_choiceOutput G X X {c} (Finset.Subset.refl X)
      (padded_centre_forestPart G X c X hp)
    have h1 := padded_c0_card G X c X D' P' T' hp (Or.inl rfl) hout
    have h2 := h.2.2 X D' P' T' hXK hout
    omega
  · intro C hC
    obtain ⟨D', P', T', hout⟩ := exists_choiceOutput G X (C ∩ X) {c} Finset.inter_subset_right
      (padded_centre_forestPart G X c (C ∩ X) hp)
    have h1 := padded_guided_card G X c C D' P' T' hp (hseed C hC) hout
    have h2 := h.2.2 (C ∩ X) D' P' T' (hCK C hC) hout
    omega

/-- `J` dominates `X` from inside `X`. -/
def IsXDominating {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X J : Finset V) : Prop :=
  J ⊆ X ∧ ∀ x ∈ X, x ∈ J ∨ ∃ y ∈ J, G.Adj y x

/-- `J` is a smallest subset of `X` that dominates `X`. -/
def IsMinXDominating {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X J : Finset V) : Prop :=
  IsXDominating G X J ∧ ∀ J', IsXDominating G X J' → J.card ≤ J'.card

/-- On a padded graph with `n ≥ 2|X| + 2` vertices, `{c} ∪ J` is a minimum dominating set for a
smallest subset `J` of `X` that dominates `X`: the optimum is `|J| + 1`. -/
theorem padded_optimum {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (J : Finset V) (hp : IsPadded G X c)
    (hn : 2 * X.card + 2 ≤ Fintype.card V) (hJ : IsMinXDominating G X J) :
    IsMinimumDominating G (insert c J) ∧ (insert c J).card = J.card + 1 := by
  have hcJ : c ∉ J := fun h => hp.centre_not_mem (hJ.1.1 h)
  have hcard : (insert c J).card = J.card + 1 := by
    rw [Finset.card_insert_eq_ite]
    simp only [hcJ, ↓reduceIte]
  refine ⟨⟨?_, ?_⟩, hcard⟩
  · intro v
    by_cases hv : v ∈ X
    · rcases hJ.1.2 v hv with h | ⟨y, hy, hadj⟩
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inr ⟨y, Finset.mem_insert_of_mem hy, hadj⟩
    · rcases hp.star v hv with h | hadj
      · exact Or.inl (by rw [h]; exact Finset.mem_insert_self c J)
      · exact Or.inr ⟨c, Finset.mem_insert_self c J, hadj⟩
  · intro C' hC'
    rw [hcard]
    by_cases hc : c ∈ C'
    · have hxd : IsXDominating G X (C' ∩ X) := by
        refine ⟨Finset.inter_subset_right, ?_⟩
        intro x hx
        rcases hC' x with h | ⟨u, hu, hadj⟩
        · exact Or.inl (Finset.mem_inter.2 ⟨h, hx⟩)
        · have huX : u ∈ X := by
            by_contra hux
            exact hp.disjoint x hx u hux hadj.symm
          exact Or.inr ⟨u, Finset.mem_inter.2 ⟨hu, huX⟩, hadj⟩
      have h1 : J.card ≤ (C' ∩ X).card := hJ.2 _ hxd
      have hsub : insert c (C' ∩ X) ⊆ C' := by
        intro v hv
        rcases Finset.mem_insert.1 hv with h | h
        · rw [h]
          exact hc
        · exact (Finset.mem_inter.1 h).1
      have h2 := Finset.card_le_card hsub
      have hcn : c ∉ C' ∩ X := fun h => hp.centre_not_mem (Finset.mem_inter.1 h).2
      rw [Finset.card_insert_eq_ite] at h2
      simp only [hcn, ↓reduceIte] at h2
      omega
    · have hsub : (insert c X)ᶜ ⊆ C' := by
        intro v hv
        rw [Finset.mem_compl] at hv
        have hvX : v ∉ X := fun h => hv (Finset.mem_insert_of_mem h)
        have hvc : v ≠ c := fun h => hv (by rw [h]; exact Finset.mem_insert_self c X)
        rcases hC' v with h | ⟨u, hu, hadj⟩
        · exact h
        · exfalso
          have huX : u ∉ X := fun hux => hp.disjoint u hux v hvX hadj
          by_cases huc : u = c
          · exact hc (by rw [← huc]; exact hu)
          · exact hp.leaves u v huX hvX huc hvc hadj
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_compl, Finset.card_insert_eq_ite] at h2
      simp only [hp.centre_not_mem, ↓reduceIte] at h2
      have h3 : J.card ≤ X.card := Finset.card_le_card hJ.1.1
      omega

/-- On a padded graph with `n ≥ 2|X| + 2` vertices, when `C ∩ X ∈ K` for a dominating set `C`, the
output of `c0` has at least `γ = |J| + 1` and at most `|C ∩ X| + 1` vertices; it is optimal when
`C ∩ X` is a smallest subset of `X` that dominates `X`. -/
theorem padded_guided_sandwich {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (J : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (hp : IsPadded G X c) (hn : 2 * X.card + 2 ≤ Fintype.card V)
    (hJ : IsMinXDominating G X J) (h : IsC0Output G X K I D P T) (hC : IsDominating G C)
    (hCK : C ∩ X ∈ K) : J.card + 1 ≤ T.card ∧ T.card ≤ (C ∩ X).card + 1 := by
  obtain ⟨hopt, hcard⟩ := padded_optimum G X c J hp hn hJ
  have h1 := hopt.2 T (c0_isDominating G X K I D P T h)
  obtain ⟨D', P', T', hout⟩ := exists_choiceOutput G X (C ∩ X) {c} Finset.inter_subset_right
    (padded_centre_forestPart G X c (C ∩ X) hp)
  have h2 := padded_guided_card G X c C D' P' T' hp hC hout
  have h3 := h.2.2 (C ∩ X) D' P' T' hCK hout
  omega

/-- A lower bound for the concrete strategy. On a padded graph with `n ≥ 2|X| + 2` vertices, when
every dominating set `C` of the seeds contains `X` (so that the choices `X`, `∅`, `C ∩ X`, the
union and the majority of the seeds are all `X` or `∅`), every output of `c0` has exactly `|X| + 1`
vertices, while the optimum has `|J| + 1` vertices for a smallest set `J ⊆ X` dominating `X`.
Hence the ratio of the output to the optimum is `(|X| + 1) / (|J| + 1)`. -/
theorem padded_seeds_lower {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (J : Finset V) (seeds : List (Finset V))
    (K : Set (Finset V)) (I D P T : Finset V) (hp : IsPadded G X c)
    (hn : 2 * X.card + 2 ≤ Fintype.card V) (hJ : IsMinXDominating G X J)
    (hXC : ∀ C ∈ seeds, X ⊆ C)
    (hK : ∀ L ∈ K, L = X ∨ L = ∅ ∨ ∃ C ∈ seeds, L = C ∩ X)
    (h : IsC0Output G X K I D P T) :
    T.card = X.card + 1 ∧ IsMinimumDominating G (insert c J) ∧
      (insert c J).card = J.card + 1 := by
  refine ⟨?_, padded_optimum G X c J hp hn hJ⟩
  rcases hK I h.1 with hI | hI | ⟨C, hC, hI⟩
  · exact padded_c0_card G X c I D P T hp (Or.inl hI) h.2.1
  · exact padded_c0_card G X c I D P T hp (Or.inr hI) h.2.1
  · have hI' : I = X := by
      rw [hI]
      exact Finset.inter_eq_right.2 (hXC C hC)
    exact padded_c0_card G X c I D P T hp (Or.inl hI') h.2.1

end Vega
