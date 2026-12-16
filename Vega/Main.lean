module

public import Mathlib
public import Vega.CitedResults
public import Vega.Portfolio

@[expose] public section

/-!
# The main theorem: a Furones better than `2` on cover graphs implies `P = NP`

`thm_main` combines the NP-hardness of approximating the vertex cover within a factor below `2`
with the algorithm Furones as formalized in this repository.

* The cover graph `coverGraph G` of a graph `G` has the vertices of `G` and one vertex for each
  edge `e` of `G`, adjacent to the two ends of `e`; the edges of `G` are kept. `IsCoverGraph H`
  states that `H` is such a graph, for a graph without isolated vertices, up to a renumbering of
  the vertices.
* Proved here: a vertex cover of a graph without isolated vertices gives a dominating set of its
  cover graph of the same size (`cover_isDominating`), and a dominating set of the cover graph
  gives a vertex cover of the graph of at most the same size (`toCover_isVertexCover`,
  `toCover_card`); hence the minimum dominating sets of `coverGraph G` and the minimum vertex
  covers of `G` have the same size. The transport of an algorithm on the graphs on `Fin m` to an
  algorithm on the graphs on `Fin n` through these maps is `coverAlg`, and
  `ugCoverHard_of` derives the hardness of the dominating set on cover graphs from the hardness of
  the vertex cover.
* Cited: `VertexCoverHard`: unless `P = NP`, no polynomial-time algorithm returns a vertex cover of
  at most `2 - ε` times the minimum for any fixed `ε > 0`. It is proved by OpenAI, *The
  Factor-Two Hardness Threshold for Vertex Cover* (2026), with a formalization in Lean, and
  follows from the Unique Games Conjecture [Khot and Regev, *Vertex cover might be hard to
  approximate to within `2 - ε`*, J. Comput. System Sci. 74 (2008) 335--349], which OpenAI proves
  in *The Unique Games Theorem* (2026); see https://github.com/openai/math and Moshkovitz, ECCC
  report TR26-353. `CoverClosed`: the map `A ↦ coverAlg A` sends polynomial-time algorithms to
  polynomial-time algorithms (the cover graph and the set of vertices of an edge set are
  computed in polynomial time). The classes of polynomial-time algorithms and the proposition
  `P = NP` are parameters, as in `Vega.CitedResults`.
* The algorithm Furones is a function `F : DSAlg` whose output on every graph is the output of the
  portfolio of `Vega.Portfolio` for some list of candidate sets (`IsPortfolioOutput`);
  `Vega.Linear` (`furones_programs_linear`) proves that the steps of its programs are linear in the
  number of vertices and edges.

The condition of the theorem is that, from some number of vertices on, the output of Furones on
the cover graphs has at most `2 - ε` times the vertices of every dominating set.
-/

namespace Vega

/-- `C` contains an end of every edge of `G`. -/
def IsVertexCover {V : Type*} (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C

/-- An algorithm that returns a set of vertices of each graph on `n` vertices. -/
abbrev VCAlg : Type := ∀ n : ℕ, SimpleGraph (Fin n) → Finset (Fin n)

/-- The relation that generates the cover graph of `G`: on the vertices of `G` the adjacency of
`G`, and a vertex of `G` is related to an edge of `G` that it is an end of. -/
def coverRel {V : Type*} (G : SimpleGraph V) : V ⊕ G.edgeSet → V ⊕ G.edgeSet → Prop :=
  fun a b => Sum.elim (fun u => Sum.elim (fun v => G.Adj u v) (fun e => u ∈ (e : Sym2 V)) b)
    (fun _ => False) a

/-- The cover graph of `G`: the vertices of `G` and one vertex for each edge, adjacent to its two
ends; the edges of `G` are kept. -/
def coverGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) :=
  SimpleGraph.fromRel (coverRel G)

/-- `H` is, up to a renumbering of its vertices, the cover graph of a graph without isolated
vertices. -/
def IsCoverGraph {m : ℕ} (H : SimpleGraph (Fin m)) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (e : Fin m ≃ Fin n ⊕ G.edgeSet),
    (∀ v : Fin n, ∃ u, G.Adj v u) ∧ ∀ a b, H.Adj a b ↔ (coverGraph G).Adj (e a) (e b)

/-- A symmetric pair has a member. -/
theorem exists_end {V : Type*} (e : Sym2 V) : ∃ a, a ∈ e := by
  induction e using Sym2.ind with
  | h a b => exact ⟨a, Sym2.mem_mk_left a b⟩

/-- An end of a pair. -/
noncomputable def endOf {V : Type*} (e : Sym2 V) : V := Classical.choose (exists_end e)

theorem endOf_mem {V : Type*} (e : Sym2 V) : endOf e ∈ e := Classical.choose_spec (exists_end e)

/-- An edge of `G` is a pair of adjacent vertices. -/
theorem edge_ends {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    ∃ a b, (e : Sym2 V) = s(a, b) ∧ G.Adj a b := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b => exact ⟨a, b, rfl, (SimpleGraph.mem_edgeSet G).1 he⟩

/-- A vertex cover of a graph without isolated vertices is a dominating set of its cover graph. -/
theorem cover_isDominating {V : Type*} (G : SimpleGraph V) (C : Finset V)
    (hno : ∀ v, ∃ u, G.Adj v u) (hC : IsVertexCover G C) :
    IsDominating (coverGraph G) (C.map Function.Embedding.inl) := by
  intro x
  rcases x with v | e
  · by_cases hv : v ∈ C
    · exact Or.inl (Finset.mem_map.2 ⟨v, hv, rfl⟩)
    · obtain ⟨u, hu⟩ := hno v
      have huC : u ∈ C := by
        rcases hC v u hu with h | h
        · exact absurd h hv
        · exact h
      refine Or.inr ⟨Sum.inl u, Finset.mem_map.2 ⟨u, huC, rfl⟩, ?_⟩
      rw [coverGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => hu.ne (Sum.inl.inj h).symm, Or.inl hu.symm⟩
  · obtain ⟨a, b, hab, hadj⟩ := edge_ends G e
    rcases hC a b hadj with h | h
    · refine Or.inr ⟨Sum.inl a, Finset.mem_map.2 ⟨a, h, rfl⟩, ?_⟩
      rw [coverGraph, SimpleGraph.fromRel_adj]
      refine ⟨Sum.inl_ne_inr, Or.inl ?_⟩
      show a ∈ (e : Sym2 V)
      rw [hab]
      exact Sym2.mem_mk_left a b
    · refine Or.inr ⟨Sum.inl b, Finset.mem_map.2 ⟨b, h, rfl⟩, ?_⟩
      rw [coverGraph, SimpleGraph.fromRel_adj]
      refine ⟨Sum.inl_ne_inr, Or.inl ?_⟩
      show b ∈ (e : Sym2 V)
      rw [hab]
      exact Sym2.mem_mk_right a b

/-- The vertex cover obtained from a set of vertices of the cover graph: each edge vertex is
replaced by one of its ends. -/
noncomputable def toCover {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (D : Finset (V ⊕ G.edgeSet)) : Finset V :=
  D.image (Sum.elim id (fun e : G.edgeSet => endOf (e : Sym2 V)))

theorem toCover_card {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (D : Finset (V ⊕ G.edgeSet)) : (toCover G D).card ≤ D.card :=
  Finset.card_image_le

/-- A dominating set of the cover graph gives a vertex cover of `G`. -/
theorem toCover_isVertexCover {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (D : Finset (V ⊕ G.edgeSet)) (hD : IsDominating (coverGraph G) D) :
    IsVertexCover G (toCover G D) := by
  intro u v huv
  have he : s(u, v) ∈ G.edgeSet := (SimpleGraph.mem_edgeSet G).2 huv
  rcases hD (Sum.inr ⟨s(u, v), he⟩) with h | ⟨x, hx, hadj⟩
  · have hmem : endOf s(u, v) ∈ toCover G D :=
      Finset.mem_image.2 ⟨Sum.inr ⟨s(u, v), he⟩, h, rfl⟩
    rcases Sym2.mem_iff.1 (endOf_mem s(u, v)) with h1 | h1
    · left
      rw [← h1]
      exact hmem
    · right
      rw [← h1]
      exact hmem
  · rw [coverGraph, SimpleGraph.fromRel_adj] at hadj
    rcases x with w | f
    · rcases hadj.2 with h1 | h1
      · have hw : w ∈ s(u, v) := h1
        have hwC : w ∈ toCover G D := Finset.mem_image.2 ⟨Sum.inl w, hx, rfl⟩
        rcases Sym2.mem_iff.1 hw with h2 | h2
        · left
          rw [← h2]
          exact hwC
        · right
          rw [← h2]
          exact hwC
      · exact False.elim h1
    · rcases hadj.2 with h1 | h1
      · exact False.elim h1
      · exact False.elim h1

/-- A dominating set of a renumbered graph gives a dominating set of the graph. -/
theorem isDominating_comap_equiv {W : Type*} {m : ℕ} (Gc : SimpleGraph W) (e : W ≃ Fin m)
    (D : Finset (Fin m)) (hD : IsDominating (Gc.comap e.symm) D) :
    IsDominating Gc (D.map e.symm.toEmbedding) := by
  intro w
  rcases hD (e w) with h | ⟨u, hu, hadj⟩
  · left
    exact Finset.mem_map.2 ⟨e w, h, by simp⟩
  · right
    refine ⟨e.symm u, Finset.mem_map.2 ⟨u, hu, rfl⟩, ?_⟩
    simpa using hadj

/-- A dominating set of a graph gives a dominating set of its renumbering. -/
theorem isDominating_map_equiv {W : Type*} {m : ℕ} (Gc : SimpleGraph W) (e : W ≃ Fin m)
    (D : Finset W) (hD : IsDominating Gc D) :
    IsDominating (Gc.comap e.symm) (D.map e.toEmbedding) := by
  intro a
  rcases hD (e.symm a) with h | ⟨u, hu, hadj⟩
  · left
    exact Finset.mem_map.2 ⟨e.symm a, h, by simp⟩
  · right
    refine ⟨e u, Finset.mem_map.2 ⟨u, hu, rfl⟩, ?_⟩
    simpa using hadj

/-- The number of vertices of the cover graph of `G`, and its numbering by `Fin`. -/
noncomputable def coverSize {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Classical.choose (Finite.exists_equiv_fin (Fin n ⊕ G.edgeSet))

noncomputable def coverEquiv {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fin n ⊕ G.edgeSet ≃ Fin (coverSize G) :=
  Classical.choice (Classical.choose_spec (Finite.exists_equiv_fin (Fin n ⊕ G.edgeSet)))

theorem le_coverSize {n : ℕ} (G : SimpleGraph (Fin n)) : n ≤ coverSize G := by
  have h := Fintype.card_le_of_embedding
    ((Function.Embedding.inl : Fin n ↪ Fin n ⊕ G.edgeSet).trans (coverEquiv G).toEmbedding)
  simpa using h

/-- The algorithm on the graphs on `Fin n` that builds the cover graph of `G` numbered by
`Fin (coverSize G)`, runs `A` on it and returns the vertex cover given by its output. -/
noncomputable def coverAlg (A : DSAlg) : VCAlg := fun n G =>
  toCover G ((A (coverSize G) ((coverGraph G).comap (coverEquiv G).symm)).map
    (coverEquiv G).symm.toEmbedding)

/-- Cited: the minimum vertex cover is NP-hard to approximate within a factor `2 - ε` for every
`ε > 0`: a polynomial-time algorithm that returns on the graphs of at least `n0` vertices and no
isolated vertex a vertex cover of at most `2 - ε` times the minimum implies `P = NP`.
OpenAI, *The Factor-Two Hardness Threshold for Vertex Cover* (2026); it follows from the Unique
Games Conjecture [Khot and Regev, 2008]. -/
def VertexCoverHard (PolyTimeVC : VCAlg → Prop) (PEqNP : Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∃ B : VCAlg, PolyTimeVC B ∧ ∃ n0 : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsVertexCover G (B n G) ∧
        (n0 ≤ n → (∀ v, ∃ u, G.Adj v u) → ∀ C : Finset (Fin n), IsVertexCover G C →
          ((B n G).card : ℝ) ≤ (2 - ε) * C.card)) → PEqNP

/-- Cited: the algorithm `coverAlg A` is polynomial-time when `A` is; the cover graph, its
numbering and the replacement of the edge vertices by ends are computed in polynomial time. -/
def CoverClosed (PolyTimeVC : VCAlg → Prop) (PolyTime : DSAlg → Prop) : Prop :=
  ∀ A : DSAlg, PolyTime A → PolyTimeVC (coverAlg A)

/-- A polynomial-time algorithm that returns on the cover graphs of at least `m0` vertices a
dominating set of at most `(2 - ε)` times the minimum implies `P = NP`. -/
def UGCoverHard (PolyTime : DSAlg → Prop) (PEqNP : Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∃ A : DSAlg, PolyTime A ∧ ∃ m0 : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      IsDominating H (A m H) ∧
        (m0 ≤ m → IsCoverGraph H → ∀ D : Finset (Fin m), IsDominating H D →
          ((A m H).card : ℝ) ≤ (2 - ε) * D.card)) → PEqNP

/-- The hardness of the dominating set on cover graphs follows from the hardness of the vertex
cover. -/
theorem ugCoverHard_of (PolyTime : DSAlg → Prop) (PolyTimeVC : VCAlg → Prop) (PEqNP : Prop)
    (hVC : VertexCoverHard PolyTimeVC PEqNP) (hcl : CoverClosed PolyTimeVC PolyTime) :
    UGCoverHard PolyTime PEqNP := by
  intro ε hε hex
  obtain ⟨A, hA, m0, hm0⟩ := hex
  refine hVC ε hε ⟨coverAlg A, hcl A hA, m0, fun n G => ⟨?_, fun hn hno C hC => ?_⟩⟩
  · exact toCover_isVertexCover G _
      (isDominating_comap_equiv (coverGraph G) (coverEquiv G) _
        (hm0 (coverSize G) ((coverGraph G).comap (coverEquiv G).symm)).1)
  · have hH : IsCoverGraph ((coverGraph G).comap (coverEquiv G).symm) :=
      ⟨n, G, (coverEquiv G).symm, hno, fun a b => Iff.rfl⟩
    have hD : IsDominating ((coverGraph G).comap (coverEquiv G).symm)
        ((C.map Function.Embedding.inl).map (coverEquiv G).toEmbedding) :=
      isDominating_map_equiv (coverGraph G) (coverEquiv G) _ (cover_isDominating G C hno hC)
    have h1 := (hm0 (coverSize G) ((coverGraph G).comap (coverEquiv G).symm)).2
      (le_trans hn (le_coverSize G)) hH _ hD
    simp only [Finset.card_map] at h1
    have h2 : (coverAlg A n G).card ≤
        (A (coverSize G) ((coverGraph G).comap (coverEquiv G).symm)).card :=
      (toCover_card G _).trans (Finset.card_map _).le
    have h3 : ((coverAlg A n G).card : ℝ) ≤
        (A (coverSize G) ((coverGraph G).comap (coverEquiv G).symm)).card := by
      exact_mod_cast h2
    exact le_trans h3 h1

/-- Main theorem. Suppose that `F` returns on every graph the output of a portfolio, that `F`
runs in polynomial time, and that for some `ε > 0` and from some number `m0` of vertices on, its
output on the cover graphs has at most `2 - ε` times the vertices of every dominating set. Then
`P = NP`, by the hardness of the vertex cover within `2 - ε`. -/
theorem thm_main (PolyTime : DSAlg → Prop) (PolyTimeVC : VCAlg → Prop) (PEqNP : Prop)
    (hVC : VertexCoverHard PolyTimeVC PEqNP) (hcl : CoverClosed PolyTimeVC PolyTime)
    (F : DSAlg) (hpoly : PolyTime F)
    (hF : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ cs : List (Finset (Fin n)), IsPortfolioOutput G cs (F n G))
    (hratio : ∃ ε : ℝ, 0 < ε ∧ ∃ m0 : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)), m0 ≤ m →
      IsCoverGraph H → ∀ D : Finset (Fin m), IsDominating H D →
        ((F m H).card : ℝ) ≤ (2 - ε) * D.card) :
    PEqNP := by
  obtain ⟨ε, hε, m0, hm0⟩ := hratio
  refine ugCoverHard_of PolyTime PolyTimeVC PEqNP hVC hcl ε hε
    ⟨F, hpoly, m0, fun m H => ⟨?_, fun hm hc D hD => hm0 m H hm hc D hD⟩⟩
  obtain ⟨cs, hcs⟩ := hF m H
  exact portfolio_dominating H cs (F m H) hcs

end Vega
