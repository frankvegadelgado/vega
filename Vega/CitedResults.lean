module

public import Mathlib
public import Vega.PadGraph
public import Vega.Hardness
public import Vega.Treewidth
public import Vega.Costs
public import Vega.TreeDP

@[expose] public section

/-!
# Published results used as explicit hypotheses

Section `sec:hard` rests on published results whose proofs are not formalized and whose
statements need the classes P and NP, which Mathlib does not define. This module states exactly
what the paper uses from them, as hypotheses with references, and proves everything that follows
from them. The class of polynomial-time algorithms and the proposition `P = NP` are parameters
(`PolyTime`, `PolyTimeFVS`, `PEqNP`) that the hypotheses and the theorems leave abstract.

* `DominatingSetNPHard`: the minimum dominating set problem is NP-hard
  [Garey and Johnson, *Computers and Intractability*, W. H. Freeman, 1979]: a polynomial-time
  algorithm that returns minimum dominating sets, on all graphs of at least `m0` vertices,
  implies `P = NP`.
* `DinurSteurer`: unless `P = NP` there is no polynomial-time `(1 - ε) ln n`-approximation of the
  minimum dominating set for any fixed `ε > 0`
  [Dinur and Steurer, STOC 2014, 624--633]; see also Koutis, Włodarczyk and Zehavi,
  arXiv:2309.15645.
* `GapDSHard`: the constant-gap Dominating Set hardness used by `Vega.Main`
  [Chlebík and Chlebíková, Information and Computation 206(11), 2008, Theorem 3].
* `FurerYu4`, `FurerYu5`, `FurerYu6` (instances of `SetCoverApprox`): polynomial-time algorithms
  with ratios 1.5208, 1.7333 and 1.8667 for monotone formulas in which each variable occurs in at
  most four, five and six clauses (k-Set Cover) [Fürer and Yu, arXiv:1109.3418, 2011], used by
  `Vega.BoundedOccurrence`.
* `PaddingClosed`: a polynomial-time algorithm for graphs given with a feedback vertex set gives a
  polynomial-time algorithm for arbitrary graphs through the padding map `padGraph` (whose output
  has `padSize δ m ≤ 2 m^{1/δ}` vertices, polynomial in `m` for fixed `δ`) and the restriction
  `restrictSet`, both computable in polynomial time.

From them the file proves the two statements of Proposition `prop:hard`:
`hardness_exact` (the NP-hardness on graphs given with a feedback vertex set of at most `n^δ`
vertices) and `hardness_approx` (the inapproximability).

The other published results used in the paper are stated in the same way, with their references:

* `TreewidthEquivalence`: a graph has a tree decomposition of width at most `k` exactly when its
  vertices have an elimination ordering of width at most `k`
  [Bodlaender, *A partial `k`-arboretum of graphs with bounded treewidth*, Theoretical Computer
  Science 209 (1998) 1--45, doi 10.1016/S0304-3975(97)00228-4]. With it, `treewidth_decomposition`
  gives Lemma `lem:tw` in the form of tree decompositions.
* `ExpectedLinearTime`: the expected running time of a program that makes `s` elementary steps,
  each an operation on an array or on a hash table, is at most `c s` for a constant `c`
  [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*, hash tables with universal
  hashing; Cook and Reckhow, *Time bounded random access machines*, J. Comput. System Sci. 7
  (1973) 354--375]. With it, the expected times of the computations of `Vega.Costs` and
  `Vega.TreeDP` follow from the numbers of steps proved there: `buildCost_expected` and
  `dp_expected`.
* `ThreePowTwUpper` and `SETHLowerBound`: a minimum dominating set of a graph given with a tree
  decomposition of width `k` is computed in `O(3^k n)` time, and under the Strong Exponential Time
  Hypothesis no algorithm runs in `(3 - ε)^k n^{O(1)}` time for any `ε > 0`
  [Lokshtanov, Marx and Saurabh, SODA 2011, 777--789].
* `BakerSteps`: the layered algorithm with window `k` on a planar graph of `n` vertices makes at
  most `c 8^k k n` steps [Baker, J. ACM 41 (1994) 153--180]; with `k = 1` it is linear.
* `TwoApprox`: for every `d` a `2`-approximation of the minimum dominating set in `O(2^{|X|} n)`
  time, for a set `X` such that the graph without `X` has treewidth at most `d`
  [Koutis, Włodarczyk and Zehavi, arXiv:2309.15645].

The classes of running times are parameters (`RunsIn`), as `PolyTime` is.
-/

namespace Vega

/-- An algorithm for the minimum dominating set: for every `n`, a map from the graphs on `Fin n`
to sets of vertices. -/
abbrev DSAlg : Type := ∀ n : ℕ, SimpleGraph (Fin n) → Finset (Fin n)

/-- An algorithm that is also given a set of vertices (a feedback vertex set). -/
abbrev DSAlgFVS : Type := ∀ n : ℕ, SimpleGraph (Fin n) → Finset (Fin n) → Finset (Fin n)

/-- Cited: Garey and Johnson. A polynomial-time algorithm returning minimum dominating sets on
the graphs of at least `m0` vertices implies `P = NP`. -/
def DominatingSetNPHard (PolyTime : DSAlg → Prop) (PEqNP : Prop) : Prop :=
  (∃ A : DSAlg, PolyTime A ∧ ∃ m0 : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      IsDominating H (A m H) ∧
        (m0 ≤ m → ∀ D : Finset (Fin m), IsDominating H D → (A m H).card ≤ D.card)) → PEqNP

/-- Cited: Dinur and Steurer. A polynomial-time algorithm returning on the graphs of at least `m0`
vertices a dominating set of at most `(1 - ε) ln m` times the minimum implies `P = NP`. -/
def DinurSteurer (PolyTime : DSAlg → Prop) (PEqNP : Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∃ A : DSAlg, PolyTime A ∧ ∃ m0 : ℕ, ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      IsDominating H (A m H) ∧
        (m0 ≤ m → ∀ D : Finset (Fin m), IsDominating H D →
          ((A m H).card : ℝ) ≤ (1 - ε) * Real.log (m : ℝ) * D.card)) → PEqNP

/-- The padded graph has at least `m + 2` vertices: `padSize δ m = max(⌈m^{1/δ}⌉, m + 2)`. -/
theorem le_padSize (δ : ℝ) (m : ℕ) : m + 2 ≤ padSize δ m := le_max_right _ _

/-- The padded graph has at least `m` vertices, so `Fin m` embeds in `Fin (padSize δ m)`. -/
theorem m_le_padSize (δ : ℝ) (m : ℕ) : m ≤ padSize δ m := by
  have := le_padSize δ m
  omega

/-- The set returned by `B` on the padded graph of `H`, given the modulator `padX`. -/
noncomputable def padOut (δ : ℝ) (B : DSAlgFVS) (m : ℕ) (H : SimpleGraph (Fin m)) :
    Finset (Fin (padSize δ m)) :=
  B (padSize δ m) (padGraph m (padSize δ m) H) (padX m (padSize δ m))

/-- The algorithm for arbitrary graphs obtained from `B` by padding and restriction. -/
noncomputable def reduceAlg (δ : ℝ) (B : DSAlgFVS) : DSAlg := fun m H =>
  if 2 ≤ m then restrictSet (m_le_padSize δ m) (padOut δ B m H) else Finset.univ

/-- Cited: polynomial-time algorithms are closed under the padding and restriction maps. -/
def PaddingClosed (PolyTimeFVS : DSAlgFVS → Prop) (PolyTime : DSAlg → Prop) (δ : ℝ) : Prop :=
  ∀ B : DSAlgFVS, PolyTimeFVS B → PolyTime (reduceAlg δ B)

/-- For `m ≥ 2`, `reduceAlg` pads `H`, runs the algorithm with the modulator `padX` and restricts the answer to `H`. -/
theorem reduce_eq (δ : ℝ) (B : DSAlgFVS) (m : ℕ) (hm : 2 ≤ m) (H : SimpleGraph (Fin m)) :
    reduceAlg δ B m H = restrictSet (m_le_padSize δ m) (padOut δ B m H) := by
  simp only [reduceAlg, hm, ↓reduceIte]

/-- For `m < 2`, `reduceAlg` returns all the vertices, which is a dominating set. -/
theorem reduce_small (δ : ℝ) (B : DSAlgFVS) (m : ℕ) (hm : m < 2) (H : SimpleGraph (Fin m)) :
    reduceAlg δ B m H = Finset.univ := by
  have hm' : ¬ 2 ≤ m := by omega
  simp only [reduceAlg, hm', ↓reduceIte]

/-- The padded graph of `H` and its modulator satisfy the hypotheses of the algorithm: the
modulator is a feedback vertex set with at most `n'^δ` vertices. -/
theorem padded_instance (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) (hm : 2 ≤ m)
    (H : SimpleGraph (Fin m)) :
    ForestOutside (padGraph m (padSize δ m) H) (padX m (padSize δ m)) ∧
      ((padX m (padSize δ m)).card : ℝ) ≤ (padSize δ m : ℝ) ^ δ := by
  have hlt : m < padSize δ m := by
    have := le_padSize δ m
    omega
  refine ⟨padded_forestOutside _ _ _ (padGraph_padded H hlt), ?_⟩
  rw [card_padX (m_le_padSize δ m)]
  exact (hardness_size_bounds δ m hδ hδ1 hm).1

/-- The set returned for `H` is a dominating set of `H` when the algorithm returns a dominating
set of the padded graph. -/
theorem reduce_dominating (δ : ℝ) (B : DSAlgFVS) (m : ℕ) (hm : 2 ≤ m) (H : SimpleGraph (Fin m))
    (hB : IsDominating (padGraph m (padSize δ m) H) (padOut δ B m H)) :
    IsDominating H (reduceAlg δ B m H) := by
  rw [reduce_eq δ B m hm H]
  exact (restrict_dominating H (le_padSize δ m) _ hB).1

/-- The ratio transfer: if the algorithm returns on the padded graph a dominating set of at most
`ρ` times the size of every dominating set, the set returned for `H` has at most `(2ρ - 1)` times
the size of every dominating set of `H`. -/
theorem reduce_ratio (δ : ℝ) (B : DSAlgFVS) (ρ : ℝ) (hρ : 1 ≤ ρ) (m : ℕ) (hm : 2 ≤ m)
    (H : SimpleGraph (Fin m))
    (hdom : IsDominating (padGraph m (padSize δ m) H) (padOut δ B m H))
    (hrat : ∀ E : Finset (Fin (padSize δ m)), IsDominating (padGraph m (padSize δ m) H) E →
      ((padOut δ B m H).card : ℝ) ≤ ρ * E.card)
    (D : Finset (Fin m)) (hD : IsDominating H D) :
    ((reduceAlg δ B m H).card : ℝ) ≤ (2 * ρ - 1) * D.card := by
  rw [reduce_eq δ B m hm H]
  obtain ⟨_, hRc⟩ := restrict_dominating H (le_padSize δ m) _ hdom
  obtain ⟨hEd, hEc⟩ := pad_dominating H (le_padSize δ m) D hD
  have h3 := hrat _ hEd
  have h1 : ((restrictSet (m_le_padSize δ m) (padOut δ B m H)).card : ℝ) + 1 ≤
      (padOut δ B m H).card := by exact_mod_cast hRc
  have h2 : ((insert (padCentre m (padSize δ m) (by have := le_padSize δ m; omega))
      (D.image (padIncl (m_le_padSize δ m)))).card : ℝ) ≤ D.card + 1 := by
    exact_mod_cast hEc
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ ρ)
  have hDne : D.Nonempty := by
    rcases hD ⟨0, by omega⟩ with h | ⟨u, hu, _⟩
    · exact ⟨_, h⟩
    · exact ⟨u, hu⟩
  have hD1 : (1 : ℝ) ≤ D.card := by exact_mod_cast Finset.card_pos.2 hDne
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) (sub_nonneg.2 hD1)]

/-- Proposition `prop:hard`, NP-hardness: a polynomial-time algorithm that returns minimum
dominating sets of the graphs on `n` vertices given with a feedback vertex set of at most `n^δ`
vertices implies `P = NP`. -/
theorem hardness_exact (PolyTime : DSAlg → Prop) (PolyTimeFVS : DSAlgFVS → Prop) (PEqNP : Prop)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hNP : DominatingSetNPHard PolyTime PEqNP) (hcl : PaddingClosed PolyTimeFVS PolyTime δ)
    (B : DSAlgFVS) (hBp : PolyTimeFVS B)
    (hB : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (X : Finset (Fin n)), ForestOutside G X →
      (X.card : ℝ) ≤ (n : ℝ) ^ δ →
        IsDominating G (B n G X) ∧
          ∀ D : Finset (Fin n), IsDominating G D → (B n G X).card ≤ D.card) :
    PEqNP := by
  refine hNP ⟨reduceAlg δ B, hcl B hBp, 2, ?_⟩
  intro m H
  by_cases hm : 2 ≤ m
  · obtain ⟨hfo, hcard⟩ := padded_instance δ hδ hδ1 m hm H
    obtain ⟨hdom, hmin⟩ := hB _ _ _ hfo hcard
    refine ⟨reduce_dominating δ B m hm H hdom, fun _ D hD => ?_⟩
    have hrat : ∀ E : Finset (Fin (padSize δ m)), IsDominating (padGraph m (padSize δ m) H) E →
        ((padOut δ B m H).card : ℝ) ≤ 1 * E.card := by
      intro E hE
      rw [one_mul]
      exact_mod_cast hmin E hE
    have h := reduce_ratio δ B 1 le_rfl m hm H hdom hrat D hD
    have h' : ((reduceAlg δ B m H).card : ℝ) ≤ D.card := by linarith
    exact_mod_cast h'
  · refine ⟨?_, fun hm0 => absurd hm0 hm⟩
    rw [reduce_small δ B m (by omega) H]
    intro v
    exact Or.inl (Finset.mem_univ v)

/-- Proposition `prop:hard`, inapproximability: a polynomial-time algorithm that returns on the
graphs on `n` vertices given with a feedback vertex set of at most `n^δ` vertices a dominating set
of at most `ρ(n)` times the minimum, where `2 ρ(n) - 1 ≤ (1 - ε) δ ln(n/2)` and `ρ(n) ≥ 1` from
some `N` on, implies `P = NP`. -/
theorem hardness_approx (PolyTime : DSAlg → Prop) (PolyTimeFVS : DSAlgFVS → Prop)
    (PEqNP : Prop) (δ ε : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (N : ℕ) (ρ : ℕ → ℝ)
    (hρ : ∀ n : ℕ, N ≤ n →
      1 ≤ ρ n ∧ 2 * ρ n - 1 ≤ (1 - ε) * δ * Real.log ((n : ℝ) / 2))
    (hDS : DinurSteurer PolyTime PEqNP) (hcl : PaddingClosed PolyTimeFVS PolyTime δ)
    (B : DSAlgFVS) (hBp : PolyTimeFVS B)
    (hB : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (X : Finset (Fin n)), ForestOutside G X →
      (X.card : ℝ) ≤ (n : ℝ) ^ δ →
        IsDominating G (B n G X) ∧
          (N ≤ n → ∀ D : Finset (Fin n), IsDominating G D →
            ((B n G X).card : ℝ) ≤ ρ n * D.card)) :
    PEqNP := by
  have hε1 : ε ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have hm : 2 ≤ max N 2 := le_max_right _ _
    have hn := le_padSize δ (max N 2)
    have hN : N ≤ padSize δ (max N 2) := by
      have := le_max_left N 2
      omega
    obtain ⟨h1, h2⟩ := hρ _ hN
    have h4 : (4 : ℝ) ≤ (padSize δ (max N 2) : ℝ) := by
      exact_mod_cast (by omega : 4 ≤ padSize δ (max N 2))
    have hlog : 0 < Real.log ((padSize δ (max N 2) : ℝ) / 2) := Real.log_pos (by linarith)
    have hneg : (1 - ε) * δ * Real.log ((padSize δ (max N 2) : ℝ) / 2) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hδ) hlog
    linarith
  refine hDS ε hε ⟨reduceAlg δ B, hcl B hBp, max N 2, ?_⟩
  intro m H
  by_cases hm : 2 ≤ m
  · obtain ⟨hfo, hcard⟩ := padded_instance δ hδ hδ1 m hm H
    obtain ⟨hdom, hrat⟩ := hB _ _ _ hfo hcard
    refine ⟨reduce_dominating δ B m hm H hdom, fun hm0 D hD => ?_⟩
    have hmN : N ≤ m := le_trans (le_max_left _ _) hm0
    have hn : N ≤ padSize δ m := by
      have := le_padSize δ m
      omega
    obtain ⟨h1, h2⟩ := hρ _ hn
    have hr := reduce_ratio δ B (ρ (padSize δ m)) h1 m hm H hdom (hrat hn) D hD
    have hchain := hardness_ratio_chain δ ε (ρ (padSize δ m)) m hδ hδ1 hε1 hm h2
    exact le_trans hr (mul_le_mul_of_nonneg_right hchain (Nat.cast_nonneg _))
  · refine ⟨?_, fun hm0 => absurd (le_trans (le_max_right _ _) hm0) hm⟩
    rw [reduce_small δ B m (by omega) H]
    intro v
    exact Or.inl (Finset.mem_univ v)

/-- A tree decomposition of width at most `k`: a tree whose nodes carry bags of at most `k + 1`
vertices, such that every vertex and every edge is in some bag and the bags containing a vertex
induce a connected subtree. -/
def HasTreeDecomposition {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (T : Type) (t : SimpleGraph T) (bag : T → Set V), t.IsTree ∧ (∀ v, ∃ i, v ∈ bag i) ∧
    (∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i) ∧
    (∀ v, (t.induce {i | v ∈ bag i}).Connected) ∧ ∀ i, (bag i).encard ≤ ((k + 1 : ℕ) : ℕ∞)

/-- Cited: Bodlaender (1998). Treewidth at most `k` by tree decompositions is the same as by
elimination orderings of width at most `k` (`ElimOK`), on finite graphs. -/
def TreewidthEquivalence : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    HasTreeDecomposition G k ↔ ElimOK k Finset.univ G

/-- Lemma `lem:tw` in the form of tree decompositions, from the cited equivalence: a graph with a
feedback vertex set `X` has a tree decomposition of width at most `|X| + 1`. -/
theorem treewidth_decomposition (hE : TreewidthEquivalence) {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (hX : ForestOutside G X) :
    HasTreeDecomposition G (X.card + 1) :=
  (hE V G (X.card + 1)).2 (treewidth_of_forestOutside G X hX)

/-- Cited: Cormen, Leiserson, Rivest and Stein; Cook and Reckhow. A program that makes `s`
elementary steps (array accesses and hash table operations) has expected running time `E s` at
most `c s`, for a constant `c ≥ 0`. `E` is the expected running time as a function of the number
of steps. -/
def ExpectedLinearTime (E : ℕ → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ s : ℕ, E s ≤ c * (s : ℝ)

/-- Computing `near`, `P_I` and `S_I` takes expected time at most `c (4m + 2n)` under
`ExpectedLinearTime`, from the number of steps `buildCost_le`. -/
theorem buildCost_expected {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X I D : Finset V) (E : ℕ → ℝ) (c : ℝ)
    (hE : ExpectedLinearTime E c) :
    E (buildCost G X I D) ≤ c * ((4 * G.edgeFinset.card + 2 * Fintype.card V : ℕ) : ℝ) := by
  have h1 := hE.2 (buildCost G X I D)
  have h2 : (buildCost G X I D : ℝ) ≤ ((4 * G.edgeFinset.card + 2 * Fintype.card V : ℕ) : ℝ) := by
    exact_mod_cast buildCost_le G X I D
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hE.1)

/-- The dynamic program on a rooted forest of `G - X` takes expected time at most
`c (2 |V(F)| + 1)` under `ExpectedLinearTime`, from the number of calls `dp_calls`. -/
theorem dp_expected {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (F : RF V)
    (hF : IsRooted G X F) (E : ℕ → ℝ) (c : ℝ) (hE : ExpectedLinearTime E c) :
    E F.calls ≤ c * ((2 * F.verts.card + 1 : ℕ) : ℝ) := by
  rw [dp_calls G X F hF]
  exact hE.2 _

/-- An algorithm for the minimum dominating set that is given a tree decomposition of width `k`. -/
abbrev TWAlg : Type := ∀ n : ℕ, SimpleGraph (Fin n) → ℕ → Finset (Fin n)

/-- `A` returns minimum dominating sets of the graphs of treewidth at most `k`. -/
def TWExact (A : TWAlg) : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)), HasTreeDecomposition G k →
    IsDominating G (A n G k) ∧ ∀ D : Finset (Fin n), IsDominating G D → (A n G k).card ≤ D.card

/-- Cited: Lokshtanov, Marx and Saurabh (SODA 2011). Some algorithm computes minimum dominating
sets in time `c 3^k n`; `RunsIn A f` states that `A` runs in time at most `f n k`. -/
def ThreePowTwUpper (RunsIn : TWAlg → (ℕ → ℕ → ℝ) → Prop) : Prop :=
  ∃ (A : TWAlg) (c : ℝ), TWExact A ∧ RunsIn A (fun n k => c * 3 ^ k * n)

/-- Cited: Lokshtanov, Marx and Saurabh (SODA 2011). If for some `ε > 0` and `c` an algorithm
computes minimum dominating sets in time `c (3 - ε)^k n^c`, then the Strong Exponential Time
Hypothesis `SETH` fails. -/
def SETHLowerBound (RunsIn : TWAlg → (ℕ → ℕ → ℝ) → Prop) (SETH : Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → (∃ (A : TWAlg) (c : ℝ), TWExact A ∧
    RunsIn A (fun n k => c * (3 - ε) ^ k * (n : ℝ) ^ c)) → ¬ SETH

/-- An algorithm given a graph, a set `X` and a bound `d`. -/
abbrev ModAlg : Type := ∀ n : ℕ, SimpleGraph (Fin n) → Finset (Fin n) → ℕ → Finset (Fin n)

/-- Cited: Koutis, Włodarczyk and Zehavi (arXiv:2309.15645). For every `d` there are an algorithm
and a constant `c` such that, for every graph and set `X` with `G - X` of treewidth at most `d`,
the algorithm returns a dominating set of at most twice the minimum, in time `c 2^{|X|} n`. -/
def TwoApprox (RunsIn : ModAlg → (ℕ → ℕ → ℝ) → Prop) : Prop :=
  ∀ d : ℕ, ∃ (A : ModAlg) (c : ℝ),
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (X : Finset (Fin n)),
      HasTreeDecomposition (G.induce {v | v ∉ X}) d →
        IsDominating G (A n G X d) ∧
          ∀ D : Finset (Fin n), IsDominating G D → (A n G X d).card ≤ 2 * D.card) ∧
    RunsIn A (fun n s => c * 2 ^ s * n)

/-- Cited: Baker (*Approximation algorithms for NP-complete problems on planar graphs*, J. ACM 41
(1994) 153--180). The layered algorithm with window `k` on a planar graph of `n` vertices makes at
most `c 8^k k n` elementary steps, for a constant `c`; `bakerSteps n k` stands for the steps that
`baker_ptas` makes on such a graph with window `k` (`k = 1` in Furones). It is used in
`Vega.MeteredBaker`. -/
def BakerSteps (bakerSteps : ℕ → ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ n k : ℕ, bakerSteps n k ≤ c * (8 ^ k * k * n)

/-- A gap instance asks for domination within the budget versus above twice the budget. -/
structure GapDSInstance where
  n : ℕ
  graph : SimpleGraph (Fin n)
  budget : ℕ

def GapDSInstance.Yes (p : GapDSInstance) : Prop :=
  ∃ C, IsDominating p.graph C ∧ C.card ≤ p.budget

def GapDSInstance.No (p : GapDSInstance) : Prop :=
  ∀ C, IsDominating p.graph C → 2 * p.budget < C.card

abbrev GapDSDecider := GapDSInstance → Bool

/-- Published constant-gap hardness of Dominating Set. A polynomial-time distinguisher
between the two cases implies P = NP. For a gap larger than two, see Chlebík and Chlebíková
(Information and Computation 206(11), 2008, 1264–1275), Theorem 3 and its gap reduction.
https://doi.org/10.1016/j.ic.2008.07.003 -/
def GapDSHard (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) : Prop :=
  (∃ A, PolyTime A ∧ ∀ p, (p.Yes → A p = true) ∧ (p.No → A p = false)) → PEqNP

/-- A monotone CNF formula on the variables `Fin nvars`: each clause is a set of variables and
stands for their disjunction. -/
structure MonotoneCNF where
  nvars : ℕ
  clauses : List (Finset (Fin nvars))

/-- The set `S` of true variables satisfies every clause. -/
def MonotoneCNF.Satisfies (φ : MonotoneCNF) (S : Finset (Fin φ.nvars)) : Prop :=
  ∀ c ∈ φ.clauses, (c ∩ S).Nonempty

instance MonotoneCNF.decidableSatisfies (φ : MonotoneCNF) (S : Finset (Fin φ.nvars)) :
    Decidable (φ.Satisfies S) :=
  inferInstanceAs (Decidable (∀ c ∈ φ.clauses, (c ∩ S).Nonempty))

/-- Every variable occurs in at most `k` clauses. -/
def MonotoneCNF.MaxOcc (φ : MonotoneCNF) (k : ℕ) : Prop :=
  ∀ x : Fin φ.nvars,
    φ.clauses.countP (fun (c : Finset (Fin φ.nvars)) => decide (x ∈ c)) ≤ k

/-- A gap instance of Min-Ones Monotone SAT: some satisfying set has at most `budget` true
ones (YES) versus every satisfying set has more than twice `budget` true ones (NO). -/
structure MonoGapInstance where
  formula : MonotoneCNF
  budget : ℕ

def MonoGapInstance.Yes (p : MonoGapInstance) : Prop :=
  ∃ S : Finset (Fin p.formula.nvars), p.formula.Satisfies S ∧ S.card ≤ p.budget

def MonoGapInstance.No (p : MonoGapInstance) : Prop :=
  ∀ S : Finset (Fin p.formula.nvars), p.formula.Satisfies S → 2 * p.budget < S.card

abbrev MonoGapDecider := MonoGapInstance → Bool

/-- Algorithms that return a set of true variables for every monotone formula. -/
abbrev MonoAlg := (φ : MonotoneCNF) → Finset (Fin φ.nvars)

/-- Cited: Fürer and Yu (*Packing-based approximation algorithm for the k-Set Cover problem*,
2011, arXiv:1109.3418) give a polynomial-time algorithm for k-Set Cover with ratio 1.5208 for
`k = 4` (the earlier ratio `H_4 - 1/2 = 19/12` is due to Duh and Fürer, *Approximation of k-Set
Cover by semi-local optimization*, STOC 1997, 256--264). A monotone formula in which
each variable occurs in at most four clauses is an instance of 4-Set Cover: the variables are the sets
and the clauses are the elements. Stated on such formulas: an algorithm `A` in the class
`PolyTimeAlg` returns, for every satisfiable formula, a satisfying set of true variables with at
most `1.5208` times the true variables of every satisfying set. -/
def FurerYu4 (PolyTimeAlg : MonoAlg → Prop) : Prop :=
  ∃ A : MonoAlg, PolyTimeAlg A ∧ ∀ φ : MonotoneCNF, φ.MaxOcc 4 →
    ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ 15208 * S.card

/-- An algorithm in the class `PolyTimeAlg` returns, for every satisfiable monotone formula in
which each variable occurs in at most `k` clauses, a satisfying set with at most `r / 10000`
times the true variables of every satisfying set: k-Set Cover with ratio `r / 10000`. -/
def SetCoverApprox (PolyTimeAlg : MonoAlg → Prop) (k r : ℕ) : Prop :=
  ∃ A : MonoAlg, PolyTimeAlg A ∧ ∀ φ : MonotoneCNF, φ.MaxOcc k →
    ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ r * S.card

/-- Cited: Fürer and Yu (*Packing-based approximation algorithm for the k-Set Cover problem*,
2011, arXiv:1109.3418), ratio 1.7333 for 5-Set Cover. -/
def FurerYu5 (PolyTimeAlg : MonoAlg → Prop) : Prop :=
  SetCoverApprox PolyTimeAlg 5 17333

/-- Cited: Fürer and Yu (*Packing-based approximation algorithm for the k-Set Cover problem*,
2011, arXiv:1109.3418), ratio 1.8667 for 6-Set Cover. -/
def FurerYu6 (PolyTimeAlg : MonoAlg → Prop) : Prop :=
  SetCoverApprox PolyTimeAlg 6 18667

/-- The NO case with a factor `c`: every dominating set has more than `c` times the budget. -/
def GapDSInstance.NoFactor (p : GapDSInstance) (c : ℕ) : Prop :=
  ∀ C, IsDominating p.graph C → c * p.budget < C.card

/-- The NO case with a factor `c` for monotone formulas: every satisfying set has more than `c`
times the budget of true ones. -/
def MonoGapInstance.NoFactor (p : MonoGapInstance) (c : ℕ) : Prop :=
  ∀ S : Finset (Fin p.formula.nvars), p.formula.Satisfies S → c * p.budget < S.card

/-- Cited: Duh and Fürer (*Approximation of k-Set Cover by semi-local optimization*, STOC 1997,
256--264) give a polynomial-time algorithm for k-Set Cover with ratio `H_k - 1/2` for every
`k ≥ 3`, where `H_k` is the `k`-th harmonic number. Stated with `SetCoverApprox`: every
`r / 10000 ≥ H_k - 1/2` is a ratio of a polynomial-time algorithm for k-Set Cover. For Minimum
Dominating Set on graphs of maximum degree `Δ` this is the ratio `H_{Δ+1} - 1/2`. -/
def DuhFurer (PolyTimeAlg : MonoAlg → Prop) : Prop :=
  ∀ k r : ℕ, 3 ≤ k → (10000 : ℚ) * (harmonic k - 1 / 2) ≤ (r : ℚ) →
    SetCoverApprox PolyTimeAlg k r

/-- Cited: Dominating Set is NP-hard on graphs of maximum degree 3 (Garey and Johnson, *Computers
and Intractability*, 1979, problem GT2, for planar graphs of maximum degree 3; Chlebík and
Chlebíková, Information and Computation 206(11), 2008, Theorem 6, for bipartite graphs of maximum
degree 3). A polynomial-time algorithm that decides `γ(G) ≤ b` on the graphs in which every
vertex has at most three neighbours implies `P = NP`. -/
def DSMaxDegree3Hard (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) : Prop :=
  (∃ A : GapDSDecider, PolyTime A ∧ ∀ p : GapDSInstance,
    (∀ (x : Fin p.n) (T : Finset (Fin p.n)), (∀ v ∈ T, p.graph.Adj v x) → T.card ≤ 3) →
      (A p = true ↔ p.Yes)) → PEqNP

/-- Cited: constant-factor hardness of Dominating Set. For every constant `c`, a polynomial-time
distinguisher between `γ(G) ≤ b` and `γ(G) > c b` implies `P = NP` (Dinur and Steurer,
*Analytical approach to parallel repetition*, STOC 2014: hardness within `(1 - ε) ln n`, through
the standard reduction from Set Cover). -/
def GapDSHardFactor (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (c : ℕ) : Prop :=
  (∃ A : GapDSDecider, PolyTime A ∧
    ∀ p : GapDSInstance, (p.Yes → A p = true) ∧ (p.NoFactor c → A p = false)) → PEqNP

/-- The NO case with a real factor `ρ`: every dominating set has more than `ρ` times the
budget. -/
def GapDSInstance.NoReal (p : GapDSInstance) (ρ : ℝ) : Prop :=
  ∀ C, IsDominating p.graph C → ρ * (p.budget : ℝ) < (C.card : ℝ)

/-- Hardness of the gap problem with factor `ρ` on a class `S` of instances: a polynomial-time
distinguisher between `γ(G) ≤ b` and `γ(G) > ρ b` on the instances of `S` implies `P = NP`. -/
def GapDSHardOn (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (S : GapDSInstance → Prop)
    (ρ : ℝ) : Prop :=
  (∃ A : GapDSDecider, PolyTime A ∧ ∀ p : GapDSInstance, S p →
    (p.Yes → A p = true) ∧ (p.NoReal ρ → A p = false)) → PEqNP

/-- Cited: Chlebík and Chlebíková (Information and Computation 206(11), 2008, Theorem 3). There
are constants `K > 0` and `B₀ ≥ 3` such that, for every `B ≥ B₀`, Minimum Dominating Set is
NP-hard to approximate within `ln B - K ln ln B` on the (bipartite) graphs of maximum degree at
most `B`. Stated as hardness of the gap problem with that factor on the instances in which every
vertex has at most `B` neighbours. -/
def ChlebikDegreeHard (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) : Prop :=
  ∃ (K : ℝ) (B₀ : ℕ), 0 < K ∧ 3 ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B →
    GapDSHardOn PolyTime PEqNP
      (fun (p : GapDSInstance) => ∀ (x : Fin p.n) (T : Finset (Fin p.n)),
        (∀ v ∈ T, p.graph.Adj v x) → T.card ≤ B)
      (Real.log (B : ℝ) - K * Real.log (Real.log (B : ℝ)))

end Vega
