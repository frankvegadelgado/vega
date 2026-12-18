module

public import Vega.BoundedOccurrence
public import Vega.EvenRegular

@[expose] public section

/-!
# NP-hardness of Dominating Set on `k`-regular triangle-free graphs

The reductions of `Vega.RegularTriangleFree` and `Vega.EvenRegular` are turned into maps between
instances on `Fin n` (`oddRegInstance`, `evenRegInstance`), and the cited hardness of Dominating
Set on graphs of maximum degree 3 (`DSMaxDegree3Hard`) is transferred:

* `regularTF_odd_hard`: for odd `k ≥ 3`, a polynomial-time algorithm that decides `γ(G) ≤ b` on
  the `k`-regular triangle-free graphs implies `P = NP`;
* `regularTF_even_hard`: the same for even `k ≥ 4`.

`regular_elim_width_ge`: every elimination ordering of a `k`-regular graph has width at least
`k`.
`regularTF_boundedTW_exact`: from the cited algorithm in time `c 3^t n`, the problem is solved
exactly on the `k`-regular triangle-free graphs given with a tree decomposition of width at most
`2 k + 2`.

The hypothesis `compose` of each theorem states that the running-time class is closed under
composition with the reduction.
-/

namespace Vega

/-! ## Renaming the vertices -/

theorem comap_yes_iff {V U : Type*} (G : SimpleGraph V) (e : V ≃ U) (b : ℕ) :
    (∃ D : Finset U, IsDominating (G.comap e.symm) D ∧ D.card ≤ b) ↔
      ∃ B : Finset V, IsDominating G B ∧ B.card ≤ b := by
  classical
  constructor
  · rintro ⟨D, hD, hcard⟩
    refine ⟨D.image e.symm, ?_, le_trans Finset.card_image_le hcard⟩
    intro v
    rcases hD (e v) with h | ⟨u, hu, hadj⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨e v, h, e.symm_apply_apply v⟩)
    · have h2 : G.Adj (e.symm u) (e.symm (e v)) := hadj
      rw [Equiv.symm_apply_apply] at h2
      exact Or.inr ⟨e.symm u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, h2⟩
  · rintro ⟨B, hB, hcard⟩
    refine ⟨B.image e, ?_, le_trans Finset.card_image_le hcard⟩
    intro v
    rcases hB (e.symm v) with h | ⟨u, hu, hadj⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨e.symm v, h, e.apply_symm_apply v⟩)
    · have h2 : G.Adj (e.symm (e u)) (e.symm v) := by
        rw [Equiv.symm_apply_apply]
        exact hadj
      exact Or.inr ⟨e u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, h2⟩

theorem comap_noTriangle {V U : Type*} (G : SimpleGraph V) (e : V ≃ U) (hG : NoTriangle G) :
    NoTriangle (G.comap e.symm) :=
  fun (a b c : U) hab hbc hac => hG (e.symm a) (e.symm b) (e.symm c) hab hbc hac

theorem comap_vdeg {V U : Type*} [Fintype V] [Fintype U] (G : SimpleGraph V) (e : V ≃ U)
    (x : U) : vdeg (G.comap e.symm) x = vdeg G (e.symm x) := by
  classical
  obtain ⟨N, hN, hc⟩ := vdeg_spec G (e.symm x)
  have hM : ∀ y : U, y ∈ N.image e ↔ (G.comap e.symm).Adj x y := by
    intro y
    constructor
    · intro h
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp h
      have h2 : G.Adj (e.symm x) (e.symm y) := by
        rw [← hzy, Equiv.symm_apply_apply]
        exact (hN z).mp hz
      exact h2
    · intro h
      have h2 : G.Adj (e.symm x) (e.symm y) := h
      exact Finset.mem_image.mpr ⟨e.symm y, (hN _).mpr h2, e.apply_symm_apply y⟩
  rw [vdeg_eq_card (G.comap e.symm) x _ hM, Finset.card_image_of_injective N e.injective, hc]

/-! ## The classes of instances -/

/-- The graph of the instance is `k`-regular and has no triangle. -/
def RegularTF (p : GapDSInstance) (k : ℕ) : Prop :=
  (∀ v : Fin p.n, vdeg p.graph v = k) ∧ NoTriangle p.graph

theorem vdeg_le_of_maxDegreeLe (p : GapDSInstance) (d : ℕ) (hdeg : MaxDegreeLe p d)
    (v : Fin p.n) : vdeg p.graph v ≤ d := by
  obtain ⟨N, hN, hc⟩ := vdeg_spec p.graph v
  rw [← hc]
  exact hdeg v N (fun (u : Fin p.n) hu => ((hN u).mp hu).symm)

/-! ## The reductions as maps between instances -/

/-- The vertices of `regularize k (parityFix (subdivide G))`. -/
abbrev OddRegVert {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V) [Fintype (DartOf G)] :
    Type _ :=
  ((V ⊕ (DartOf G × Fin 3)) ⊕ (ParityIdx (subdivide G) × Fin 7)) ⊕
    (PadIdx k (parityFix (subdivide G)) × HV k)

/-- The vertices of `regularize k (evenFix (subdivide G))`. -/
abbrev EvenRegVert {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V) [Fintype (DartOf G)] :
    Type _ :=
  (((V ⊕ (DartOf G × Fin 3)) ⊕ (V ⊕ (DartOf G × Fin 3))) ⊕
    (OddIdx (subdivide G) × Fin 8)) ⊕ (PadIdx k (evenFix (subdivide G)) × HV k)

open scoped Classical in
/-- The instance produced by the reduction for odd `k`. -/
noncomputable def oddRegInstance (k : ℕ) (p : GapDSInstance) : GapDSInstance where
  n := Fintype.card (OddRegVert k p.graph)
  graph := (regularize k (parityFix (subdivide p.graph))).comap
    (Fintype.equivFin (OddRegVert k p.graph)).symm
  budget := p.budget + Fintype.card (DartOf p.graph) +
    2 * Fintype.card (ParityIdx (subdivide p.graph)) +
    2 * Fintype.card (PadIdx k (parityFix (subdivide p.graph)))

open scoped Classical in
/-- The instance produced by the reduction for even `k`. -/
noncomputable def evenRegInstance (k : ℕ) (p : GapDSInstance) : GapDSInstance where
  n := Fintype.card (EvenRegVert k p.graph)
  graph := (regularize k (evenFix (subdivide p.graph))).comap
    (Fintype.equivFin (EvenRegVert k p.graph)).symm
  budget := 2 * (p.budget + Fintype.card (DartOf p.graph)) +
    2 * Fintype.card (OddIdx (subdivide p.graph)) +
    2 * Fintype.card (PadIdx k (evenFix (subdivide p.graph)))

open scoped Classical in
/-- For odd `k ≥ 3` and an instance of maximum degree at most `k`, the produced instance is
`k`-regular and triangle-free and has the same answer. -/
theorem oddRegInstance_spec (k : ℕ) (hk3 : 3 ≤ k) (hodd : k % 2 = 1) (p : GapDSInstance)
    (hdeg : MaxDegreeLe p k) :
    RegularTF (oddRegInstance k p) k ∧ ((oddRegInstance k p).Yes ↔ p.Yes) := by
  obtain ⟨h1, h2, h3⟩ := maxDegree_oddRegular_reduction k hk3 hodd p.graph
    (vdeg_le_of_maxDegreeLe p k hdeg)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v
    exact (comap_vdeg (regularize k (parityFix (subdivide p.graph)))
      (Fintype.equivFin (OddRegVert k p.graph)) v).trans (h1 _)
  · exact comap_noTriangle (regularize k (parityFix (subdivide p.graph)))
      (Fintype.equivFin (OddRegVert k p.graph)) h2
  · exact (comap_yes_iff (regularize k (parityFix (subdivide p.graph)))
      (Fintype.equivFin (OddRegVert k p.graph)) _).trans (h3 p.budget)

open scoped Classical in
/-- For even `k ≥ 4` and an instance of maximum degree at most `k`, the produced instance is
`k`-regular and triangle-free and has the same answer. -/
theorem evenRegInstance_spec (k : ℕ) (hk4 : 4 ≤ k) (heven : k % 2 = 0) (p : GapDSInstance)
    (hdeg : MaxDegreeLe p k) :
    RegularTF (evenRegInstance k p) k ∧ ((evenRegInstance k p).Yes ↔ p.Yes) := by
  obtain ⟨h1, h2, h3⟩ := maxDegree_evenRegular_reduction k hk4 heven p.graph
    (vdeg_le_of_maxDegreeLe p k hdeg)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v
    exact (comap_vdeg (regularize k (evenFix (subdivide p.graph)))
      (Fintype.equivFin (EvenRegVert k p.graph)) v).trans (h1 _)
  · exact comap_noTriangle (regularize k (evenFix (subdivide p.graph)))
      (Fintype.equivFin (EvenRegVert k p.graph)) h2
  · exact (comap_yes_iff (regularize k (evenFix (subdivide p.graph)))
      (Fintype.equivFin (EvenRegVert k p.graph)) _).trans (h3 p.budget)

/-! ## Width of the elimination orderings of a regular graph -/

/-- The first vertex of an elimination ordering of width at most `j` of a nonempty set has at
most `j` neighbours in the set. -/
theorem elimOK_first {U : Type*} [DecidableEq U] (j : ℕ) (A : Finset U) (S : SimpleGraph U)
    (h : ElimOK j A S) (hne : A.Nonempty) :
    ∃ v ∈ A, ∃ N : Finset U, (∀ a ∈ A, S.Adj v a → a ∈ N) ∧ N.card ≤ j := by
  cases h with
  | empty S => exact absurd hne Finset.not_nonempty_empty
  | step A S v hv N hN hk h' => exact ⟨v, hv, N, hN, hk⟩

/-- In a graph in which every vertex has `k` neighbours, every elimination ordering has width at
least `k`: the first eliminated vertex has `k` neighbours. With the cited equivalence
`TreewidthEquivalence`, the treewidth of a `k`-regular graph is at least `k`. -/
theorem regular_elim_width_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (k j : ℕ) (hreg : ∀ v : V, vdeg G v = k)
    (h : ElimOK j Finset.univ G) : k ≤ j := by
  obtain ⟨v, -, N, hN, hk⟩ := elimOK_first j Finset.univ G h Finset.univ_nonempty
  have hle : vdeg G v ≤ N.card :=
    vdeg_le_card G v N (fun (u : V) hu => hN u (Finset.mem_univ u) hu)
  rw [hreg v] at hle
  exact le_trans hle hk

/-- From the cited algorithm `ThreePowTwUpper` (time `c 3^t n` on the graphs given with a tree
decomposition of width `t`): on the `k`-regular triangle-free instances whose graph has a tree
decomposition of width at most `2 k + 2`, the algorithm run with `t = 2 k + 2` returns a minimum
dominating set, so `γ(G) ≤ b` holds exactly when its output has at most `b` vertices. For fixed
`k` the time `c 3^(2 k + 2) n` is linear in `n`. -/
theorem regularTF_boundedTW_exact (RunsIn : TWAlg → (ℕ → ℕ → ℝ) → Prop) (k : ℕ)
    (cited : ThreePowTwUpper RunsIn) :
    ∃ (A : TWAlg) (c : ℝ), RunsIn A (fun n t => c * 3 ^ t * n) ∧
      ∀ p : GapDSInstance, RegularTF p k → HasTreeDecomposition p.graph (2 * k + 2) →
        (p.Yes ↔ (A p.n p.graph (2 * k + 2)).card ≤ p.budget) := by
  obtain ⟨A, c, hA, hrun⟩ := cited
  refine ⟨A, c, hrun, fun (p : GapDSInstance) _ htd => ?_⟩
  obtain ⟨hdom, hmin⟩ := hA p.n (2 * k + 2) p.graph htd
  constructor
  · rintro ⟨C, hC, hcard⟩
    exact le_trans (hmin C hC) hcard
  · intro h
    exact ⟨_, hdom, h⟩

/-! ## Hardness -/

/-- Theorem. For odd `k ≥ 3`: from the cited NP-hardness of Dominating Set on graphs of maximum
degree 3, a polynomial-time algorithm that decides `γ(G) ≤ b` on the `k`-regular triangle-free
graphs implies `P = NP`. -/
theorem regularTF_odd_hard (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (k : ℕ)
    (hk3 : 3 ≤ k) (hodd : k % 2 = 1) (hard : DSMaxDegree3Hard PolyTime PEqNP)
    (compose : ∀ A : GapDSDecider, PolyTime A →
      PolyTime (fun (p : GapDSInstance) => A (oddRegInstance k p)))
    (alg : ∃ A : GapDSDecider, PolyTime A ∧
      ∀ p : GapDSInstance, RegularTF p k → (A p = true ↔ p.Yes)) : PEqNP := by
  obtain ⟨A, hA, hcorrect⟩ := alg
  refine hard ⟨fun (p : GapDSInstance) => A (oddRegInstance k p), compose A hA, ?_⟩
  intro p hdeg
  have hdeg' : MaxDegreeLe p k := fun x T hT => le_trans (hdeg x T hT) hk3
  obtain ⟨hreg, hyes⟩ := oddRegInstance_spec k hk3 hodd p hdeg'
  exact (hcorrect (oddRegInstance k p) hreg).trans hyes

/-- Theorem. For even `k ≥ 4`: from the cited NP-hardness of Dominating Set on graphs of maximum
degree 3, a polynomial-time algorithm that decides `γ(G) ≤ b` on the `k`-regular triangle-free
graphs implies `P = NP`. -/
theorem regularTF_even_hard (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (k : ℕ)
    (hk4 : 4 ≤ k) (heven : k % 2 = 0) (hard : DSMaxDegree3Hard PolyTime PEqNP)
    (compose : ∀ A : GapDSDecider, PolyTime A →
      PolyTime (fun (p : GapDSInstance) => A (evenRegInstance k p)))
    (alg : ∃ A : GapDSDecider, PolyTime A ∧
      ∀ p : GapDSInstance, RegularTF p k → (A p = true ↔ p.Yes)) : PEqNP := by
  obtain ⟨A, hA, hcorrect⟩ := alg
  refine hard ⟨fun (p : GapDSInstance) => A (evenRegInstance k p), compose A hA, ?_⟩
  intro p hdeg
  have hdeg' : MaxDegreeLe p k := fun x T hT => le_trans (hdeg x T hT) (by omega)
  obtain ⟨hreg, hyes⟩ := evenRegInstance_spec k hk4 heven p hdeg'
  exact (hcorrect (evenRegInstance k p) hreg).trans hyes

end Vega
