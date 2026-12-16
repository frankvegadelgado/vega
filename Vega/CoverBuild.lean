module

public import Mathlib
public import Vega.Metered
public import Vega.CoverReduction

@[expose] public section

/-!
# The construction of the cover graph as a metered program

`Vega.CoverReduction` takes the polynomial running time of the algorithm `coverAlg A` as the hypothesis
`CoverClosed`. This module proves what it rests on, in the model of `Vega.Metered` (the loops of
the program are folds over lists, each iteration reports the steps it takes):

* the program `coverBuild` reads the adjacency lists of `G` and writes the incidence lists of the
  edge vertices of `coverGraph G`, edge by edge; `mem_incLists` and `coverBuild_adj` prove that the
  lists it writes are the adjacencies between a vertex and an edge vertex of `coverGraph G`, and
  `coverBuild_steps_le` proves that it takes at most `2 n + 6 m` steps;
* the cover graph has `n + m` vertices (`coverSize_eq`), at most `n + n ^ 2` (`coverSize_le`), and
  `coverBuild_steps_bound` bounds the steps by `2 n + 6 n ^ 2`;
* a polynomial bound composes with this cost (`poly_compose`, `compose_mono`), and a number of
  steps linear in the vertices and edges, as proved for Furones in `Vega.Linear`, is a polynomial
  bound (`isPolyBound_linear`, `monotone_linear`).

What is cited is the model of running time, as in `Vega.CitedResults`: `RunsIn A T` states that
`A` takes at most `T n` steps on the graphs on `Fin n`, and `CoverCompose` states that `coverAlg A`
takes the steps of the construction, of the numbering and of the replacement of the output
(`coverStepBound`) plus the steps of `A` on the cover graph, which has at most `n + n ^ 2` vertices.
From it `coverClosed_of` proves `CoverClosed` for the polynomial-time algorithms, and
`thm_main_timed` states `thm_cover_ratio` with the running time of `F` and of `coverAlg A` given by
`RunsIn`.
-/

namespace Vega

open Finset

/-- One iteration of the construction of the incidence lists: the edge `e` gets the vertex `w_e`,
which is appended to the lists of its two ends (three steps). -/
def incStep {V : Type*} [DecidableEq V] (st : V → Finset (Sym2 V)) (e : Sym2 V) :
    (V → Finset (Sym2 V)) × ℕ :=
  (fun u => if u ∈ e then insert e (st u) else st u, 3)

/-- The incidence lists of the edge vertices, built by a loop over the edges of `G`, and the
steps of the loop. -/
noncomputable def incLists {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (V → Finset (Sym2 V)) × ℕ :=
  runLoop incStep (fun _ => (∅ : Finset (Sym2 V))) G.edgeFinset.toList

theorem foldl_inc_mem {V : Type*} [DecidableEq V] (l : List (Sym2 V)) :
    ∀ (p : (V → Finset (Sym2 V)) × ℕ) (u : V) (e : Sym2 V),
      e ∈ (l.foldl (fun q x => ((incStep q.1 x).1, q.2 + (incStep q.1 x).2)) p).1 u ↔
        e ∈ p.1 u ∨ (e ∈ l ∧ u ∈ e) := by
  induction l with
  | nil => intro p u e; simp
  | cons x l ih =>
    intro p u e
    rw [List.foldl_cons, ih]
    by_cases hu : u ∈ x <;> by_cases he : e = x <;> simp [incStep, hu, he] <;> tauto

/-- The list of `u` holds exactly the edges of `G` that `u` is an end of. -/
theorem mem_incLists {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (e : Sym2 V) :
    e ∈ (incLists G).1 u ↔ e ∈ G.edgeSet ∧ u ∈ e := by
  unfold incLists runLoop
  rw [foldl_inc_mem]
  simp

theorem sum_const_three {V : Type*} (l : List V) : (l.map (fun _ => (3 : ℕ))).sum = 3 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih] <;> omega

/-- The loop over the edges takes at most `3 m` steps. -/
theorem incLists_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (incLists G).2 ≤ 3 * G.edgeFinset.card := by
  have h := runLoop_steps_le (incStep (V := V)) (fun _ => 3) (fun _ _ => by simp [incStep])
    (fun _ => (∅ : Finset (Sym2 V))) G.edgeFinset.toList
  rw [sum_const_three, Finset.length_toList] at h
  exact h

/-- The steps of reading the adjacency lists of `G`: the closed neighbourhood of each vertex. -/
noncomputable def copyLists {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (runLoop (fun (_ : Unit) (v : V) => ((), G.degree v + 1)) ()
    (Finset.univ : Finset V).toList).2

theorem copyLists_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : copyLists G ≤ 2 * G.edgeFinset.card + Fintype.card V := by
  have h := runLoop_steps_le (fun (_ : Unit) (v : V) => ((), G.degree v + 1))
    (fun v => G.degree v + 1) (fun _ _ => Nat.le_refl _) () (Finset.univ : Finset V).toList
  rw [Finset.sum_map_toList, sum_degree_succ] at h
  exact h

/-- The construction of the cover graph: the incidence lists, and the steps of reading the lists of
`G` (`2 m + n`), of the loop over the edges (`3 m`) and of numbering the `n + m` vertices. -/
noncomputable def coverBuild {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (V → Finset (Sym2 V)) × ℕ :=
  ((incLists G).1, copyLists G + (incLists G).2 + (Fintype.card V + G.edgeFinset.card))

/-- The construction takes at most `2 n + 6 m` steps. -/
theorem coverBuild_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (coverBuild G).2 ≤ 2 * Fintype.card V + 6 * G.edgeFinset.card := by
  have h1 := copyLists_le G
  have h2 := incLists_steps_le G
  unfold coverBuild
  dsimp only
  omega

/-- The lists written by the construction are the adjacencies between a vertex and an edge vertex
of the cover graph. -/
theorem coverBuild_adj {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (e : G.edgeSet) :
    (coverGraph G).Adj (Sum.inl u) (Sum.inr e) ↔ (e : Sym2 V) ∈ (coverBuild G).1 u := by
  rw [coverGraph, SimpleGraph.fromRel_adj]
  show _ ↔ (e : Sym2 V) ∈ (incLists G).1 u
  rw [mem_incLists]
  constructor
  · rintro ⟨_, h | h⟩
    · exact ⟨e.2, h⟩
    · exact False.elim h
  · intro h
    exact ⟨Sum.inl_ne_inr, Or.inl h.2⟩

/-- The cover graph has one vertex for each vertex and each edge of `G`. -/
theorem coverSize_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    coverSize G = n + G.edgeFinset.card := by
  have h := Fintype.card_congr (coverEquiv G)
  simp only [Fintype.card_sum, Fintype.card_fin, ← SimpleGraph.edgeFinset_card] at h
  omega

/-- A graph on `n` vertices has at most `n ^ 2` edges. -/
theorem edgeFinset_card_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ n * n := by
  have h := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at h
  have h2 : n.choose 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  omega

/-- The cover graph of a graph on `n` vertices has at most `n + n ^ 2` vertices. -/
theorem coverSize_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    coverSize G ≤ n + n * n := by
  have h1 := coverSize_eq G
  have h2 := edgeFinset_card_le G
  omega

/-- The construction takes at most `2 n + 6 n ^ 2` steps on a graph on `n` vertices. -/
theorem coverBuild_steps_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (coverBuild G).2 ≤ 2 * n + 6 * (n * n) := by
  have h1 := coverBuild_steps_le G
  have h2 := edgeFinset_card_le G
  rw [Fintype.card_fin] at h1
  have h3 : 6 * G.edgeFinset.card ≤ 6 * (n * n) := Nat.mul_le_mul_left 6 h2
  omega

/-- The steps charged to `coverAlg A` besides those of `A`: the construction
(`2 n + 6 n ^ 2`), and the numbering and the replacement of the output, one step for each of the at
most `n + n ^ 2` vertices of the cover graph, twice. -/
def coverStepBound (n : ℕ) : ℕ := (2 * n + 6 * (n * n)) + 2 * (n + n * n)

/-- A bound `T n ≤ c (n + 1) ^ k` on the steps. -/
def IsPolyBound (T : ℕ → ℕ) : Prop := ∃ k c : ℕ, ∀ n, T n ≤ c * (n + 1) ^ k

/-- An algorithm is polynomial-time when it runs in `T` steps for a nondecreasing polynomial
bound `T`; `RunsIn A T` states that `A` takes at most `T n` steps on the graphs on `Fin n`. -/
def PolyOf {α : Type*} (RunsIn : α → (ℕ → ℕ) → Prop) (A : α) : Prop :=
  ∃ T : ℕ → ℕ, Monotone T ∧ IsPolyBound T ∧ RunsIn A T

theorem poly_compose {T : ℕ → ℕ} (hT : IsPolyBound T) :
    IsPolyBound (fun n => coverStepBound n + T (n + n * n)) := by
  obtain ⟨k, c, hk⟩ := hT
  refine ⟨2 * k + 2, c * 2 ^ k + 8, fun n => ?_⟩
  show coverStepBound n + T (n + n * n) ≤ (c * 2 ^ k + 8) * (n + 1) ^ (2 * k + 2)
  have h1 : n + n * n + 1 ≤ 2 * (n + 1) ^ 2 := by nlinarith
  have hpow : (n + 1) ^ (2 * k) ≤ (n + 1) ^ (2 * k + 2) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ (2 * k + 2) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have h2 : T (n + n * n) ≤ c * 2 ^ k * (n + 1) ^ (2 * k + 2) := by
    calc T (n + n * n) ≤ c * (n + n * n + 1) ^ k := hk _
      _ ≤ c * (2 * (n + 1) ^ 2) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 k)
      _ = c * 2 ^ k * (n + 1) ^ (2 * k) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ c * 2 ^ k * (n + 1) ^ (2 * k + 2) := Nat.mul_le_mul_left _ hpow
  have h3 : coverStepBound n ≤ 8 * (n + 1) ^ (2 * k + 2) := by
    unfold coverStepBound
    have h4 : 2 * n + 6 * (n * n) + 2 * (n + n * n) ≤ 8 * (n + 1) ^ 2 := by nlinarith
    exact le_trans h4 (Nat.mul_le_mul_left 8 hpow2)
  calc coverStepBound n + T (n + n * n)
      ≤ 8 * (n + 1) ^ (2 * k + 2) + c * 2 ^ k * (n + 1) ^ (2 * k + 2) := Nat.add_le_add h3 h2
    _ = (c * 2 ^ k + 8) * (n + 1) ^ (2 * k + 2) := by ring

theorem compose_mono {T : ℕ → ℕ} (hT : Monotone T) :
    Monotone (fun n => coverStepBound n + T (n + n * n)) := by
  intro a b hab
  show coverStepBound a + T (a + a * a) ≤ coverStepBound b + T (b + b * b)
  have h1 : coverStepBound a ≤ coverStepBound b := by
    unfold coverStepBound
    have h2 := Nat.mul_le_mul hab hab
    omega
  exact Nat.add_le_add h1 (hT (Nat.add_le_add hab (Nat.mul_le_mul hab hab)))

/-- A number of steps `a (n + m)`, with `m ≤ n ^ 2`, is a polynomial bound. -/
theorem isPolyBound_linear (a : ℕ) : IsPolyBound (fun n => a * (n + n * n)) :=
  ⟨2, a, fun n => by
    show a * (n + n * n) ≤ a * (n + 1) ^ 2
    exact Nat.mul_le_mul_left a (by nlinarith)⟩

theorem monotone_linear (a : ℕ) : Monotone (fun n : ℕ => a * (n + n * n)) := by
  intro x y hxy
  show a * (x + x * x) ≤ a * (y + y * y)
  exact Nat.mul_le_mul_left a (Nat.add_le_add hxy (Nat.mul_le_mul hxy hxy))

/-- Cited (model of running time): if `A` takes at most `T n` steps on the graphs on `Fin n`, with
`T` nondecreasing, then `coverAlg A` takes at most the steps of the construction, of the numbering
and of the replacement of the output (`coverStepBound`, proved above) plus the steps of `A` on the
cover graph, which has at most `n + n ^ 2` vertices. -/
def CoverCompose (RunsIn : DSAlg → (ℕ → ℕ) → Prop) (RunsInVC : VCAlg → (ℕ → ℕ) → Prop) : Prop :=
  ∀ (A : DSAlg) (T : ℕ → ℕ), Monotone T → RunsIn A T →
    RunsInVC (coverAlg A) (fun n => coverStepBound n + T (n + n * n))

/-- The cited closure of `Vega.CoverReduction` follows for the polynomial-time algorithms. -/
theorem coverClosed_of (RunsIn : DSAlg → (ℕ → ℕ) → Prop) (RunsInVC : VCAlg → (ℕ → ℕ) → Prop)
    (hc : CoverCompose RunsIn RunsInVC) : CoverClosed (PolyOf RunsInVC) (PolyOf RunsIn) := by
  rintro A ⟨T, hm, hp, hr⟩
  exact ⟨_, compose_mono hm, poly_compose hp, hc A T hm hr⟩

/-- Main theorem with the running times given by `RunsIn`: `F` takes a polynomial number of steps,
and `coverAlg A` takes the steps of `CoverCompose`. -/
theorem thm_main_timed (RunsIn : DSAlg → (ℕ → ℕ) → Prop) (RunsInVC : VCAlg → (ℕ → ℕ) → Prop)
    (PEqNP : Prop) (hVC : VertexCoverHard (PolyOf RunsInVC) PEqNP)
    (hcl : CoverCompose RunsIn RunsInVC) (F : DSAlg) (hpoly : PolyOf RunsIn F)
    (hF : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ cs : List (Finset (Fin n)), IsPortfolioOutput G cs (F n G))
    (hratio : ∃ ε : ℝ, 0 < ε ∧ ∃ m0 : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)), m0 ≤ m →
      IsCoverGraph H → ∀ D : Finset (Fin m), IsDominating H D →
        ((F m H).card : ℝ) ≤ (2 - ε) * D.card) :
    PEqNP :=
  thm_cover_ratio (PolyOf RunsIn) (PolyOf RunsInVC) PEqNP hVC (coverClosed_of RunsIn RunsInVC hcl) F
    hpoly hF hratio

end Vega
