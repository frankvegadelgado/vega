module

public import Mathlib

@[expose] public section

/-!
# Canonical standalone challenge

This file intentionally imports only Mathlib so Palomar can compile it in an
isolated canonical environment. The implementation lives in the project
modules imported by `Solution.lean`.
-/

/-!
# Dominating sets and a modulator

`IsDominating G S`: every vertex of the simple graph `G` lies in `S` or has a neighbour in `S`.
`ForestOutside G X`: `G - X` is a forest (`X` is a feedback vertex set).
-/

namespace Vega


/-- Every vertex lies in `S` or has a neighbour in `S`. -/
def IsDominating {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- `G - X` is a forest. -/
def ForestOutside {V : Type*} (G : SimpleGraph V) (X : Finset V) : Prop :=
  (G.induce {v | v ∉ X}).IsAcyclic

/-- A set of vertices containing a feedback vertex set is a feedback vertex set. -/
theorem forestOutside_superset {V : Type*}
    (G : SimpleGraph V) (X Y : Finset V) (h : ForestOutside G X)
    (hXY : X ⊆ Y) : ForestOutside G Y := by
  let f : G.induce {v | v ∉ Y} →g G.induce {v | v ∉ X} :=
    { toFun := fun v => ⟨v.1, fun hx => v.2 (hXY hx)⟩
      map_rel' := fun hr => hr }
  exact SimpleGraph.IsAcyclic.comap f (fun a b hab => Subtype.ext (Subtype.mk.inj hab)) h

end Vega

/-!
# The part of the solution inside the modulator

Let `X` be a set of vertices (a feedback vertex set when `G - X` is a forest) and `I ⊆ X` the part of
a solution inside `X`. A solution of the forest part (`ForestPart`) is a set `D` of vertices
outside `X` that dominates every vertex outside `X` that `I` does not dominate; the tree dynamic
program of Furones computes a minimum one (`IsMinForestPart`). The vertices of `X` that neither
`I` nor `D` dominate form the pending set `P` (`IsPending`), and `I ∪ D ∪ P` is a dominating set
of `G` (`choiceOutput_isDominating`). For a dominating set `C`, `D` has at most `|C \ X|` vertices
at `I = C ∩ X` (`choice_card_le`) and at `I = X` (`choice_all_card_le`).
-/

namespace Vega

open Finset


/-- `D` is a solution for the forest part at `I`: it avoids `X` and it dominates every vertex
outside `X` that `I` does not dominate. -/
def ForestPart {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D : Finset V) : Prop :=
  (∀ v ∈ D, v ∉ X) ∧
    ∀ v, v ∉ X → (∀ x ∈ I, ¬ G.Adj x v) → v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- `D` is a minimum solution for the forest part at `I`. -/
def IsMinForestPart {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D : Finset V) : Prop :=
  ForestPart G X I D ∧ ∀ D' : Finset V, ForestPart G X I D' → D.card ≤ D'.card

/-- `P` is the set of vertices of `X` that are not in `I` and have no neighbour in `I` or in `D`. -/
def IsPending {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D P : Finset V) : Prop :=
  ∀ x, x ∈ P ↔ (x ∈ X ∧ x ∉ I ∧ (∀ y ∈ I, ¬ G.Adj y x) ∧ ∀ u ∈ D, ¬ G.Adj u x)

/-- The set built for the choice `I ⊆ X`: `T = I ∪ D ∪ P` with `D` a minimum solution for the
forest part and `P` the pending set. -/
def IsChoiceOutput {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D P T : Finset V) : Prop :=
  I ⊆ X ∧ IsMinForestPart G X I D ∧ IsPending G X I D P ∧ T = I ∪ D ∪ P

/-- A dominating set `C` gives a solution `C \ X` for the forest part of `C ∩ X`. -/
theorem forestPart_of_dominating {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X C : Finset V) (hC : IsDominating G C) :
    ForestPart G X (C ∩ X) (C \ X) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    exact (mem_sdiff.1 hv).2
  · intro v hvX hno
    rcases hC v with hvC | ⟨u, huC, huv⟩
    · exact Or.inl (mem_sdiff.2 ⟨hvC, hvX⟩)
    · by_cases huX : u ∈ X
      · exact absurd huv (hno u (mem_inter.2 ⟨huC, huX⟩))
      · exact Or.inr ⟨u, mem_sdiff.2 ⟨huC, huX⟩, huv⟩

/-- A dominating set `C` gives a solution `C \ X` for the forest part of `X`. -/
theorem forestPart_all_of_dominating {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X C : Finset V)
    (hC : IsDominating G C) : ForestPart G X X (C \ X) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    exact (mem_sdiff.1 hv).2
  · intro v hvX hno
    rcases hC v with hvC | ⟨u, huC, huv⟩
    · exact Or.inl (mem_sdiff.2 ⟨hvC, hvX⟩)
    · by_cases huX : u ∈ X
      · exact absurd huv (hno u huX)
      · exact Or.inr ⟨u, mem_sdiff.2 ⟨huC, huX⟩, huv⟩

/-- A minimum solution for the forest part exists as soon as some solution does. -/
theorem exists_minForestPart {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X I D0 : Finset V) (h : ForestPart G X I D0) :
    ∃ D, IsMinForestPart G X I D := by
  classical
  have hex : ∃ n, ∃ D : Finset V, ForestPart G X I D ∧ D.card = n := ⟨D0.card, D0, h, rfl⟩
  obtain ⟨D, hD, hcard⟩ := Nat.find_spec hex
  refine ⟨D, hD, ?_⟩
  intro S hS
  rw [hcard]
  exact Nat.find_min' hex ⟨S, hS, rfl⟩

/-- The pending set exists. -/
theorem exists_pending {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X I D : Finset V) : ∃ P, IsPending G X I D P := by
  classical
  exact ⟨X.filter (fun x => x ∉ I ∧ (∀ y ∈ I, ¬ G.Adj y x) ∧ ∀ u ∈ D, ¬ G.Adj u x),
    fun x => mem_filter⟩

/-- The set of a choice exists as soon as the forest part has a solution. -/
theorem exists_choiceOutput {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X I D0 : Finset V) (hI : I ⊆ X)
    (h : ForestPart G X I D0) : ∃ D P T, IsChoiceOutput G X I D P T := by
  obtain ⟨D, hD⟩ := exists_minForestPart G X I D0 h
  obtain ⟨P, hP⟩ := exists_pending G X I D
  exact ⟨D, P, I ∪ D ∪ P, hI, hD, hP, rfl⟩

/-- The set of a choice is a dominating set of `G`. -/
theorem choiceOutput_isDominating {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X I D P T : Finset V)
    (h : IsChoiceOutput G X I D P T) : IsDominating G T := by
  obtain ⟨-, ⟨⟨-, hfor⟩, -⟩, hP, rfl⟩ := h
  intro v
  by_cases hvI : v ∈ I
  · exact Or.inl (mem_union_left _ (mem_union_left _ hvI))
  · by_cases hadjI : ∃ y ∈ I, G.Adj y v
    · obtain ⟨y, hy, hyv⟩ := hadjI
      exact Or.inr ⟨y, mem_union_left _ (mem_union_left _ hy), hyv⟩
    · push Not at hadjI
      by_cases hvX : v ∈ X
      · by_cases hadjD : ∃ u ∈ D, G.Adj u v
        · obtain ⟨u, hu, huv⟩ := hadjD
          exact Or.inr ⟨u, mem_union_left _ (mem_union_right _ hu), huv⟩
        · push Not at hadjD
          exact Or.inl (mem_union_right _ ((hP v).2 ⟨hvX, hvI, hadjI, hadjD⟩))
      · rcases hfor v hvX hadjI with hv | ⟨u, hu, huv⟩
        · exact Or.inl (mem_union_left _ (mem_union_right _ hv))
        · exact Or.inr ⟨u, mem_union_left _ (mem_union_right _ hu), huv⟩

/-- The pending set has at most `|X \ I|` vertices. -/
theorem pending_card_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X I D P : Finset V) (hP : IsPending G X I D P) :
    P.card ≤ (X \ I).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hxX, hxI, -, -⟩ := (hP x).1 hx
  exact mem_sdiff.2 ⟨hxX, hxI⟩

/-- At `I = C ∩ X` the set of the choice has at most `|C| + |X \ I|` vertices, for every
dominating set `C`. -/
theorem choice_card_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X C I D P T : Finset V) (hC : IsDominating G C)
    (hI : I = C ∩ X) (h : IsChoiceOutput G X I D P T) : T.card ≤ C.card + (X \ I).card := by
  obtain ⟨-, hD, hP, rfl⟩ := h
  subst hI
  have h1 : D.card ≤ (C \ X).card := hD.2 _ (forestPart_of_dominating G X C hC)
  have h2 : (C ∩ X).card + (C \ X).card = C.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_inter C X
  have h3 : P.card ≤ (X \ (C ∩ X)).card := pending_card_le G X (C ∩ X) D P hP
  have h4 := card_union_le ((C ∩ X) ∪ D) P
  have h5 := card_union_le (C ∩ X) D
  omega

/-- At `I = X` the set of the choice has at most `|C| + |X|` vertices, for every dominating
set `C`. -/
theorem choice_all_card_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X C D P T : Finset V) (hC : IsDominating G C)
    (h : IsChoiceOutput G X X D P T) : T.card ≤ C.card + X.card := by
  obtain ⟨-, hD, hP, rfl⟩ := h
  have h1 : D.card ≤ (C \ X).card := hD.2 _ (forestPart_all_of_dominating G X C hC)
  have h2 : (C \ X).card ≤ C.card := card_le_card (fun x hx => (mem_sdiff.1 hx).1)
  have h3 : P.card ≤ (X \ X).card := pending_card_le G X X D P hP
  have h4 : (X \ X).card = 0 := by simp
  have h5 := card_union_le (X ∪ D) P
  have h6 := card_union_le X D
  omega

end Vega

/-!
# The tree dynamic program of `c0`

The forest `G - X` is given as a rooted forest `RF`: a list of rooted trees, each tree being a root
with a forest of children (`RF.cons r children siblings`). For a set `I ⊆ X`, `near v` says that `v`
has a neighbour in `I`. A set `D` of vertices of the forest is checked by `RF.Ok`: every vertex is
dominated by `near`, by itself, by its parent or by one of its children, the roots having the
parent flag `p`.

`agg near F` is the dynamic program of the paper. It returns the four values of a forest

* `A`: the least size of `D` with `Ok F D True` (the parent of the roots is in `D`);
* `B`: the sum of the values `f₁` of the roots (`Ok F D False` and no root in `D`);
* `C`: the sum of the values `min(f₀, f₁)` of the roots (`Ok F D False`);
* `E`: the least size of `D` with `Ok F D False` and a root in `D`;

with `none` for `∞`. Each call of `agg` on a tree makes one `step`, a constant number of additions
and minima (`dp_calls`: `2 |V(G - X)| + 1` calls). `agg_correct` proves that the four values are
the minima; `dp_minimum` proves that `C` is the size of a minimum solution of the forest part
(`IsMinForestPart`) for a rooted forest of `G - X` (`IsRooted`).
-/

namespace Vega

open Finset

/-- A rooted forest: a list of rooted trees; `cons r cs rest` is the tree with root `r` and forest
of children `cs`, followed by the trees `rest`. -/
inductive RF (V : Type*) where
  /-- The empty forest. -/
  | nil : RF V
  /-- The tree with the given root and forest of children, followed by the remaining trees. -/
  | cons : V → RF V → RF V → RF V

namespace RF

/-- The vertices of a forest. -/
def verts {V : Type*} [DecidableEq V] : RF V → Finset V
  | .nil => ∅
  | .cons r cs rest => insert r (verts cs ∪ verts rest)

/-- The roots of a forest. -/
def roots {V : Type*} [DecidableEq V] : RF V → Finset V
  | .nil => ∅
  | .cons r _ rest => insert r (roots rest)

/-- The number of vertices of a forest. -/
def size {V : Type*} : RF V → ℕ
  | .nil => 0
  | .cons _ cs rest => 1 + size cs + size rest

/-- The number of calls of the recursion of the program on a forest. -/
def calls {V : Type*} : RF V → ℕ
  | .nil => 1
  | .cons _ cs rest => 1 + calls cs + calls rest

/-- A vertex occurs at most once in a forest. -/
def Distinct {V : Type*} [DecidableEq V] : RF V → Prop
  | .nil => True
  | .cons r cs rest =>
      r ∉ verts cs ∧ r ∉ verts rest ∧ Disjoint (verts cs) (verts rest) ∧ Distinct cs ∧
        Distinct rest

/-- The number of vertices of `D` in the forest, counted along the forest. -/
def cnt {V : Type*} [DecidableEq V] : RF V → Finset V → ℕ
  | .nil, _ => 0
  | .cons r cs rest, D => ((if r ∈ D then 1 else 0) + cnt cs D) + cnt rest D

/-- The number of vertices of `D` in the tree with root `r` and children `cs`. -/
def tcnt {V : Type*} [DecidableEq V] (r : V) (cs : RF V) (D : Finset V) : ℕ :=
  (if r ∈ D then 1 else 0) + cnt cs D

/-- `u` is the parent of `v` in the forest. -/
def Par {V : Type*} [DecidableEq V] : RF V → V → V → Prop
  | .nil, _, _ => False
  | .cons r cs rest, u, v => (u = r ∧ v ∈ roots cs) ∨ Par cs u v ∨ Par rest u v

/-- Every vertex of the forest is dominated by `near`, by itself, by a child, or by its parent; the
parent of a root is in `D` when `p` holds. -/
def Ok {V : Type*} [DecidableEq V] (near : V → Bool) : RF V → Finset V → Prop → Prop
  | .nil, _, _ => True
  | .cons r cs rest, D, p =>
      (near r = true ∨ r ∈ D ∨ p ∨ ∃ c ∈ roots cs, c ∈ D) ∧ Ok near cs D (r ∈ D) ∧
        Ok near rest D p

end RF

/-- A value of the program: a size or `∞` (`none`). -/
def optAdd : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a + b)
  | some _, none => none
  | none, _ => none

/-- The minimum of two values of the program. -/
def optMin : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- The four values `(A, B, C, E)` of a forest. -/
abbrev Agg : Type := Option ℕ × Option ℕ × Option ℕ × Option ℕ

/-- `f₀` of a tree: the root is in `D`. -/
def tf0 (x : Agg) : Option ℕ := optAdd (some 1) x.1

/-- `f₁` of a tree: the root is not in `D` and is dominated; `nr` is `near` of the root. -/
def tf1 (nr : Bool) (x : Agg) : Option ℕ := if nr = true then x.2.2.1 else x.2.2.2

/-- `f₂` of a tree: the root is not in `D` and is not dominated yet; `∞` when `near` holds. -/
def tf2 (nr : Bool) (x : Agg) : Option ℕ := if nr = true then none else x.2.1

/-- `min(f₀, f₁)` of a tree. -/
def tm (nr : Bool) (x : Agg) : Option ℕ := optMin (tf0 x) (tf1 nr x)

/-- `min(f₀, f₁, f₂)` of a tree. -/
def tbest (nr : Bool) (x : Agg) : Option ℕ := optMin (tm nr x) (tf2 nr x)

/-- One step of the program: the values of the forest with first tree `(r, cs)` from the values
`x` of `cs` and `y` of the other trees. -/
def step (nr : Bool) (x y : Agg) : Agg :=
  (optAdd (tbest nr x) y.1, optAdd (tf1 nr x) y.2.1, optAdd (tm nr x) y.2.2.1,
    optMin (optAdd (tf0 x) y.2.2.1) (optAdd (tf1 nr x) y.2.2.2))

/-- The dynamic program. -/
def agg {V : Type*} (near : V → Bool) : RF V → Agg
  | .nil => (some 0, some 0, some 0, none)
  | .cons r cs rest => step (near r) (agg near cs) (agg near rest)

/-- `k` is the minimum of `cost` over the sets `D ⊆ U` with `P D`, and `none` when there is none. -/
def IsOptOn {V : Type*} (U : Finset V) (cost : Finset V → ℕ) (P : Finset V → Prop)
    (k : Option ℕ) : Prop :=
  (∀ D, D ⊆ U → P D → ∃ n, k = some n ∧ n ≤ cost D) ∧
    ∀ n, k = some n → ∃ D, D ⊆ U ∧ P D ∧ cost D = n

/-- `P` depends on `D` only through the vertices of `U`. -/
def Dep {V : Type*} (U : Finset V) (P : Finset V → Prop) : Prop :=
  ∀ D D' : Finset V, (∀ v ∈ U, v ∈ D ↔ v ∈ D') → P D → P D'

/-- `optMin a b` is at most a finite value of `a`. -/
theorem optMin_left {a : Option ℕ} (b : Option ℕ) {n : ℕ} (h : a = some n) :
    ∃ n', optMin a b = some n' ∧ n' ≤ n := by
  subst h
  cases b with
  | none => exact ⟨n, rfl, le_rfl⟩
  | some m => exact ⟨min n m, rfl, min_le_left n m⟩

/-- `optMin a b` is at most a finite value of `b`. -/
theorem optMin_right (a : Option ℕ) {b : Option ℕ} {n : ℕ} (h : b = some n) :
    ∃ n', optMin a b = some n' ∧ n' ≤ n := by
  subst h
  cases a with
  | none => exact ⟨n, rfl, le_rfl⟩
  | some m => exact ⟨min m n, rfl, min_le_right m n⟩

/-- A finite `optMin a b` is a finite value of `a` or of `b`. -/
theorem optMin_eq {a b : Option ℕ} {n : ℕ} (h : optMin a b = some n) :
    a = some n ∨ b = some n := by
  cases a with
  | none =>
    cases b with
    | none => simp [optMin] at h
    | some m => exact Or.inr h
  | some x =>
    cases b with
    | none => exact Or.inl h
    | some y =>
      have h' : (some (min x y) : Option ℕ) = some n := h
      have h'' : min x y = n := Option.some.inj h'
      rcases min_choice x y with hc | hc
      · left
        rw [← h'', hc]
      · right
        rw [← h'', hc]

/-- A finite `optAdd a b` is the sum of two finite values. -/
theorem optAdd_eq {a b : Option ℕ} {n : ℕ} (h : optAdd a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ n = x + y := by
  cases a with
  | none => simp [optAdd] at h
  | some x =>
    cases b with
    | none => simp [optAdd] at h
    | some y =>
      have h' : (some (x + y) : Option ℕ) = some n := h
      exact ⟨x, y, rfl, rfl, (Option.some.inj h').symm⟩

/-- `IsOptOn` depends on the property only through its truth values. -/
theorem opt_congr {V : Type*} (U : Finset V) (cost : Finset V → ℕ) (P Q : Finset V → Prop)
    (k : Option ℕ) (h : ∀ D, P D ↔ Q D) (hP : IsOptOn U cost P k) : IsOptOn U cost Q k := by
  refine ⟨fun D hD hQ => hP.1 D hD ((h D).2 hQ), fun n hn => ?_⟩
  obtain ⟨D, hDU, hPD, hc⟩ := hP.2 n hn
  exact ⟨D, hDU, (h D).1 hPD, hc⟩

/-- The minimum over the sets with a false property is `none`. -/
theorem opt_false {V : Type*} (U : Finset V) (cost : Finset V → ℕ) :
    IsOptOn U cost (fun _ => False) none := by
  refine ⟨fun _ _ h => False.elim h, fun n hn => ?_⟩
  cases hn

/-- The minimum over the sets satisfying `P` or `Q` is the minimum of the two minima. -/
theorem opt_or {V : Type*} (U : Finset V) (cost : Finset V → ℕ) (P Q : Finset V → Prop)
    (a b : Option ℕ) (ha : IsOptOn U cost P a) (hb : IsOptOn U cost Q b) :
    IsOptOn U cost (fun D => P D ∨ Q D) (optMin a b) := by
  refine ⟨?_, ?_⟩
  · intro D hDU hD
    rcases hD with h | h
    · obtain ⟨n, hn, hle⟩ := ha.1 D hDU h
      obtain ⟨n', hn', hle'⟩ := optMin_left b hn
      exact ⟨n', hn', le_trans hle' hle⟩
    · obtain ⟨n, hn, hle⟩ := hb.1 D hDU h
      obtain ⟨n', hn', hle'⟩ := optMin_right a hn
      exact ⟨n', hn', le_trans hle' hle⟩
  · intro n hn
    rcases optMin_eq hn with h | h
    · obtain ⟨D, hDU, hPD, hc⟩ := ha.2 n h
      exact ⟨D, hDU, Or.inl hPD, hc⟩
    · obtain ⟨D, hDU, hQD, hc⟩ := hb.2 n h
      exact ⟨D, hDU, Or.inr hQD, hc⟩

/-- A disjunction of properties that depend only on `U` depends only on `U`. -/
theorem dep_or {V : Type*} (U : Finset V) (P Q : Finset V → Prop) (hP : Dep U P)
    (hQ : Dep U Q) : Dep U (fun D => P D ∨ Q D) := by
  intro D D' h hD
  rcases hD with hD | hD
  · exact Or.inl (hP D D' h hD)
  · exact Or.inr (hQ D D' h hD)

namespace RF

/-- The roots of a forest are vertices of the forest. -/
theorem roots_subset {V : Type*} [DecidableEq V] (F : RF V) : F.roots ⊆ F.verts := by
  induction F with
  | nil => exact Finset.empty_subset _
  | cons r _ rest _ ihr =>
    intro x hx
    rcases mem_insert.1 hx with h | h
    · rw [h]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_right _ (ihr h))

/-- A parent and its child are vertices of the forest. -/
theorem par_mem {V : Type*} [DecidableEq V] :
    ∀ (F : RF V) (u v : V), F.Par u v → u ∈ F.verts ∧ v ∈ F.verts := by
  intro F
  induction F with
  | nil =>
    intro u v h
    exact False.elim h
  | cons r cs rest ihc ihr =>
    intro u v h
    rcases h with ⟨hu, hv⟩ | h | h
    · refine ⟨?_, ?_⟩
      · rw [hu]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ (roots_subset cs hv))
    · obtain ⟨h1, h2⟩ := ihc u v h
      exact ⟨mem_insert_of_mem (mem_union_left _ h1), mem_insert_of_mem (mem_union_left _ h2)⟩
    · obtain ⟨h1, h2⟩ := ihr u v h
      exact ⟨mem_insert_of_mem (mem_union_right _ h1), mem_insert_of_mem (mem_union_right _ h2)⟩

/-- `cnt` depends on `D` only through the vertices of the forest. -/
theorem cnt_congr {V : Type*} [DecidableEq V] (F : RF V) (D D' : Finset V)
    (h : ∀ v ∈ F.verts, v ∈ D ↔ v ∈ D') : F.cnt D = F.cnt D' := by
  induction F with
  | nil => rfl
  | cons r cs rest ihc ihr =>
    have hr : r ∈ D ↔ r ∈ D' := h r (mem_insert_self _ _)
    have hc : cs.cnt D = cs.cnt D' :=
      ihc (fun v hv => h v (mem_insert_of_mem (mem_union_left _ hv)))
    have hs : rest.cnt D = rest.cnt D' :=
      ihr (fun v hv => h v (mem_insert_of_mem (mem_union_right _ hv)))
    show ((if r ∈ D then 1 else 0) + cs.cnt D) + rest.cnt D =
      ((if r ∈ D' then 1 else 0) + cs.cnt D') + rest.cnt D'
    rw [hc, hs]
    by_cases hrD : r ∈ D
    · have hrD' : r ∈ D' := hr.1 hrD
      simp [hrD, hrD']
    · have hrD' : r ∉ D' := fun h' => hrD (hr.2 h')
      simp [hrD, hrD']

/-- `tcnt` depends on `D` only through the vertices of the tree. -/
theorem tcnt_congr {V : Type*} [DecidableEq V] (r : V) (cs : RF V) (D D' : Finset V)
    (h : ∀ v ∈ insert r cs.verts, v ∈ D ↔ v ∈ D') : tcnt r cs D = tcnt r cs D' := by
  have hr : r ∈ D ↔ r ∈ D' := h r (mem_insert_self _ _)
  have hc : cs.cnt D = cs.cnt D' :=
    cnt_congr cs D D' (fun v hv => h v (mem_insert_of_mem hv))
  unfold tcnt
  rw [hc]
  by_cases hrD : r ∈ D
  · have hrD' : r ∈ D' := hr.1 hrD
    simp [hrD, hrD']
  · have hrD' : r ∉ D' := fun h' => hrD (hr.2 h')
    simp [hrD, hrD']

/-- `Ok` depends on `D` only through the vertices of the forest, and on `p` only through its truth value. -/
theorem ok_congr {V : Type*} [DecidableEq V] (near : V → Bool) (D D' : Finset V) :
    ∀ (F : RF V) (p p' : Prop), (∀ v ∈ F.verts, v ∈ D ↔ v ∈ D') → (p ↔ p') →
      F.Ok near D p → F.Ok near D' p' := by
  intro F
  induction F with
  | nil =>
    intro _ _ _ _ _
    exact True.intro
  | cons r cs rest ihc ihr =>
    intro p p' h hp hok
    obtain ⟨h1, h2, h3⟩ := hok
    have hr : r ∈ D ↔ r ∈ D' := h r (mem_insert_self _ _)
    refine ⟨?_, ihc (r ∈ D) (r ∈ D')
      (fun v hv => h v (mem_insert_of_mem (mem_union_left _ hv))) hr h2,
      ihr p p' (fun v hv => h v (mem_insert_of_mem (mem_union_right _ hv))) hp h3⟩
    rcases h1 with h1 | h1 | h1 | ⟨c, hc, hcD⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl (hr.1 h1))
    · exact Or.inr (Or.inr (Or.inl (hp.1 h1)))
    · exact Or.inr (Or.inr (Or.inr ⟨c, hc,
        (h c (mem_insert_of_mem (mem_union_left _ (roots_subset cs hc)))).1 hcD⟩))

/-- `Ok` depends on `p` only through its truth value. -/
theorem ok_prop_congr {V : Type*} [DecidableEq V] (near : V → Bool) (F : RF V) (D : Finset V)
    (p p' : Prop) (h : p ↔ p') : F.Ok near D p ↔ F.Ok near D p' :=
  ⟨ok_congr near D D F p p' (fun _ _ => Iff.rfl) h,
    ok_congr near D D F p' p (fun _ _ => Iff.rfl) h.symm⟩

/-- The size of a set inside `insert r (S ∪ R)` is the sum of its parts in `{r}`, `S` and `R`. -/
theorem card_split {V : Type*} [DecidableEq V] (r : V) (S R : Finset V) (hrS : r ∉ S)
    (hrR : r ∉ R) (hSR : Disjoint S R) (D : Finset V) (hD : D ⊆ insert r (S ∪ R)) :
    D.card = (if r ∈ D then 1 else 0) + (D ∩ S).card + (D ∩ R).card := by
  have hdisj : Disjoint (D ∩ S) (D ∩ R) :=
    Finset.disjoint_left.2 (fun v hv hv' =>
      Finset.disjoint_left.1 hSR (mem_inter.1 hv).2 (mem_inter.1 hv').2)
  have hrn : r ∉ (D ∩ S) ∪ (D ∩ R) := by
    intro h
    rcases mem_union.1 h with h | h
    · exact hrS (mem_inter.1 h).2
    · exact hrR (mem_inter.1 h).2
  have hcardU : ((D ∩ S) ∪ (D ∩ R)).card = (D ∩ S).card + (D ∩ R).card :=
    Finset.card_union_of_disjoint hdisj
  by_cases hrD : r ∈ D
  · have hD' : D = insert r ((D ∩ S) ∪ (D ∩ R)) := by
      ext v
      constructor
      · intro hv
        rcases mem_insert.1 (hD hv) with h | h
        · rw [h]
          exact mem_insert_self _ _
        · rcases mem_union.1 h with h | h
          · exact mem_insert_of_mem (mem_union_left _ (mem_inter.2 ⟨hv, h⟩))
          · exact mem_insert_of_mem (mem_union_right _ (mem_inter.2 ⟨hv, h⟩))
      · intro hv
        rcases mem_insert.1 hv with h | h
        · rw [h]
          exact hrD
        · rcases mem_union.1 h with h | h
          · exact (mem_inter.1 h).1
          · exact (mem_inter.1 h).1
    have hc := congrArg Finset.card hD'
    rw [Finset.card_insert_eq_ite] at hc
    simp only [hrn, ↓reduceIte] at hc
    simp only [hrD, ↓reduceIte]
    omega
  · have hD' : D = (D ∩ S) ∪ (D ∩ R) := by
      ext v
      constructor
      · intro hv
        rcases mem_insert.1 (hD hv) with h | h
        · rw [h] at hv
          exact absurd hv hrD
        · rcases mem_union.1 h with h | h
          · exact mem_union_left _ (mem_inter.2 ⟨hv, h⟩)
          · exact mem_union_right _ (mem_inter.2 ⟨hv, h⟩)
      · intro hv
        rcases mem_union.1 hv with h | h
        · exact (mem_inter.1 h).1
        · exact (mem_inter.1 h).1
    have hc := congrArg Finset.card hD'
    simp only [hrD, ↓reduceIte]
    omega

/-- For a forest with distinct vertices, `cnt` of a set of its vertices is the size of the set. -/
theorem cnt_eq_card {V : Type*} [DecidableEq V] :
    ∀ F : RF V, F.Distinct → ∀ D : Finset V, D ⊆ F.verts → F.cnt D = D.card := by
  intro F
  induction F with
  | nil =>
    intro _ D hD
    have h0 : D = ∅ := Finset.subset_empty.1 hD
    subst h0
    simp [RF.cnt]
  | cons r cs rest ihc ihr =>
    intro hnd D hD
    obtain ⟨hr1, hr2, hdis, hdc, hdr⟩ := hnd
    have hagc : ∀ v ∈ cs.verts, v ∈ D ↔ v ∈ D ∩ cs.verts :=
      fun v hv => ⟨fun h => mem_inter.2 ⟨h, hv⟩, fun h => (mem_inter.1 h).1⟩
    have hagr : ∀ v ∈ rest.verts, v ∈ D ↔ v ∈ D ∩ rest.verts :=
      fun v hv => ⟨fun h => mem_inter.2 ⟨h, hv⟩, fun h => (mem_inter.1 h).1⟩
    have e1 : cs.cnt D = (D ∩ cs.verts).card := by
      rw [cnt_congr cs D (D ∩ cs.verts) hagc]
      exact ihc hdc _ Finset.inter_subset_right
    have e2 : rest.cnt D = (D ∩ rest.verts).card := by
      rw [cnt_congr rest D (D ∩ rest.verts) hagr]
      exact ihr hdr _ Finset.inter_subset_right
    have hsplit := card_split r cs.verts rest.verts hr1 hr2 hdis D hD
    show ((if r ∈ D then 1 else 0) + cs.cnt D) + rest.cnt D = D.card
    rw [e1, e2]
    exact hsplit.symm

/-- The number of calls is `2 |F| + 1`, where `|F|` is `size`. -/
theorem calls_eq {V : Type*} : ∀ F : RF V, F.calls = 2 * F.size + 1 := by
  intro F
  induction F with
  | nil => rfl
  | cons _ cs rest ihc ihr =>
    show 1 + cs.calls + rest.calls = 2 * (1 + cs.size + rest.size) + 1
    omega

/-- For a forest with distinct vertices, `size` is the number of vertices. -/
theorem size_eq_card {V : Type*} [DecidableEq V] :
    ∀ F : RF V, F.Distinct → F.size = F.verts.card := by
  intro F
  induction F with
  | nil =>
    intro _
    simp [RF.size, RF.verts]
  | cons r cs rest ihc ihr =>
    intro hnd
    obtain ⟨hr1, hr2, hdis, hdc, hdr⟩ := hnd
    have hnr : r ∉ cs.verts ∪ rest.verts := by
      intro h
      rcases mem_union.1 h with h | h
      · exact hr1 h
      · exact hr2 h
    have h1 : (RF.cons r cs rest).verts.card = (cs.verts ∪ rest.verts).card + 1 := by
      show (insert r (cs.verts ∪ rest.verts)).card = _
      rw [Finset.card_insert_eq_ite]
      simp only [hnr, ↓reduceIte]
    rw [h1, Finset.card_union_of_disjoint hdis, ← ihc hdc, ← ihr hdr]
    show 1 + cs.size + rest.size = cs.size + rest.size + 1
    omega

end RF

open RF

/-- Adding a root that is in `D` adds one vertex to the minimum. -/
theorem lift_in {V : Type*} [DecidableEq V] (r : V) (cs : RF V) (hr : r ∉ cs.verts)
    (P : Finset V → Prop) (k : Option ℕ) (hP : Dep cs.verts P)
    (hk : IsOptOn cs.verts cs.cnt P k) :
    IsOptOn (insert r cs.verts) (tcnt r cs) (fun D => r ∈ D ∧ P D) (optAdd (some 1) k) := by
  refine ⟨?_, ?_⟩
  · rintro D - ⟨hrD, hPD⟩
    have hag : ∀ v ∈ cs.verts, v ∈ D ↔ v ∈ D ∩ cs.verts :=
      fun v hv => ⟨fun h => mem_inter.2 ⟨h, hv⟩, fun h => (mem_inter.1 h).1⟩
    obtain ⟨n, hn, hle⟩ := hk.1 (D ∩ cs.verts) Finset.inter_subset_right (hP D _ hag hPD)
    have hle' : n ≤ cs.cnt (D ∩ cs.verts) := hle
    have hc := cnt_congr cs D (D ∩ cs.verts) hag
    refine ⟨1 + n, by rw [hn]; rfl, ?_⟩
    have h1 : tcnt r cs D = 1 + cs.cnt D := by simp [tcnt, hrD]
    rw [h1, hc]
    omega
  · intro n hn
    cases k with
    | none => simp [optAdd] at hn
    | some n' =>
      have h2 : (some (1 + n') : Option ℕ) = some n := hn
      have hn' : n = 1 + n' := (Option.some.inj h2).symm
      obtain ⟨Dc, hDcU, hPDc, hDcn⟩ := hk.2 n' rfl
      have hag : ∀ v ∈ cs.verts, v ∈ Dc ↔ v ∈ insert r Dc := by
        intro v hv
        refine ⟨fun h => mem_insert_of_mem h, fun h => ?_⟩
        rcases mem_insert.1 h with h' | h'
        · rw [h'] at hv
          exact absurd hv hr
        · exact h'
      refine ⟨insert r Dc, insert_subset_insert r hDcU,
        ⟨mem_insert_self r Dc, hP Dc _ hag hPDc⟩, ?_⟩
      have hDcn' : cs.cnt Dc = n' := hDcn
      have hc := cnt_congr cs Dc (insert r Dc) hag
      have h1 : tcnt r cs (insert r Dc) = 1 + cs.cnt (insert r Dc) := by simp [tcnt]
      rw [h1, ← hc, hDcn']
      omega

/-- Adding a root that is not in `D` keeps the minimum. -/
theorem lift_out {V : Type*} [DecidableEq V] (r : V) (cs : RF V) (hr : r ∉ cs.verts)
    (P : Finset V → Prop) (k : Option ℕ) (hP : Dep cs.verts P)
    (hk : IsOptOn cs.verts cs.cnt P k) :
    IsOptOn (insert r cs.verts) (tcnt r cs) (fun D => r ∉ D ∧ P D) k := by
  refine ⟨?_, ?_⟩
  · rintro D - ⟨hrD, hPD⟩
    have hag : ∀ v ∈ cs.verts, v ∈ D ↔ v ∈ D ∩ cs.verts :=
      fun v hv => ⟨fun h => mem_inter.2 ⟨h, hv⟩, fun h => (mem_inter.1 h).1⟩
    obtain ⟨n, hn, hle⟩ := hk.1 (D ∩ cs.verts) Finset.inter_subset_right (hP D _ hag hPD)
    have hle' : n ≤ cs.cnt (D ∩ cs.verts) := hle
    have hc := cnt_congr cs D (D ∩ cs.verts) hag
    refine ⟨n, hn, ?_⟩
    have h1 : tcnt r cs D = cs.cnt D := by simp [tcnt, hrD]
    rw [h1, hc]
    exact hle'
  · intro n hn
    obtain ⟨Dc, hDcU, hPDc, hDcn⟩ := hk.2 n hn
    have hrDc : r ∉ Dc := fun h => hr (hDcU h)
    refine ⟨Dc, hDcU.trans (subset_insert r cs.verts), ⟨hrDc, hPDc⟩, ?_⟩
    have hDcn' : cs.cnt Dc = n := hDcn
    have h1 : tcnt r cs Dc = cs.cnt Dc := by simp [tcnt, hrDc]
    rw [h1, hDcn']

/-- The minimum over a tree followed by a forest is the sum of the two minima, for properties that depend on each part only. -/
theorem comp_opt {V : Type*} [DecidableEq V] (r : V) (cs rest : RF V)
    (hnd : (RF.cons r cs rest).Distinct) (Q R : Finset V → Prop) (q p : Option ℕ)
    (hQ : Dep (insert r cs.verts) Q) (hR : Dep rest.verts R)
    (hq : IsOptOn (insert r cs.verts) (tcnt r cs) Q q)
    (hp : IsOptOn rest.verts rest.cnt R p) :
    IsOptOn (RF.cons r cs rest).verts (RF.cons r cs rest).cnt (fun D => Q D ∧ R D)
      (optAdd q p) := by
  obtain ⟨-, hr2, hdis, -, -⟩ := hnd
  have hdisj : ∀ v ∈ insert r cs.verts, v ∉ rest.verts := by
    intro v hv hvr
    rcases mem_insert.1 hv with h | hv'
    · rw [h] at hvr
      exact hr2 hvr
    · exact Finset.disjoint_left.1 hdis hv' hvr
  refine ⟨?_, ?_⟩
  · rintro D - ⟨hQD, hRD⟩
    have hagt : ∀ v ∈ insert r cs.verts, v ∈ D ↔ v ∈ D ∩ insert r cs.verts :=
      fun v hv => ⟨fun h => mem_inter.2 ⟨h, hv⟩, fun h => (mem_inter.1 h).1⟩
    have hagr : ∀ v ∈ rest.verts, v ∈ D ↔ v ∈ D ∩ rest.verts :=
      fun v hv => ⟨fun h => mem_inter.2 ⟨h, hv⟩, fun h => (mem_inter.1 h).1⟩
    obtain ⟨n1, hn1, hle1⟩ :=
      hq.1 (D ∩ insert r cs.verts) Finset.inter_subset_right (hQ D _ hagt hQD)
    obtain ⟨n2, hn2, hle2⟩ := hp.1 (D ∩ rest.verts) Finset.inter_subset_right (hR D _ hagr hRD)
    have hle1' : n1 ≤ tcnt r cs (D ∩ insert r cs.verts) := hle1
    have hle2' : n2 ≤ rest.cnt (D ∩ rest.verts) := hle2
    have e1 := tcnt_congr r cs D (D ∩ insert r cs.verts) hagt
    have e2 := cnt_congr rest D (D ∩ rest.verts) hagr
    refine ⟨n1 + n2, by rw [hn1, hn2]; rfl, ?_⟩
    show n1 + n2 ≤ tcnt r cs D + rest.cnt D
    rw [e1, e2]
    exact Nat.add_le_add hle1' hle2'
  · intro n hn
    obtain ⟨n1, n2, h1, h2, hsum⟩ := optAdd_eq hn
    obtain ⟨Dt, hDtU, hQDt, hcDt⟩ := hq.2 n1 h1
    obtain ⟨Dr, hDrU, hRDr, hcDr⟩ := hp.2 n2 h2
    have hcDt' : tcnt r cs Dt = n1 := hcDt
    have hcDr' : rest.cnt Dr = n2 := hcDr
    have hagt : ∀ v ∈ insert r cs.verts, v ∈ Dt ↔ v ∈ Dt ∪ Dr := by
      intro v hv
      exact ⟨fun h => mem_union_left _ h,
        fun h => (mem_union.1 h).resolve_right (fun h' => hdisj v hv (hDrU h'))⟩
    have hagr : ∀ v ∈ rest.verts, v ∈ Dr ↔ v ∈ Dt ∪ Dr := by
      intro v hv
      exact ⟨fun h => mem_union_right _ h,
        fun h => (mem_union.1 h).resolve_left (fun h' => hdisj v (hDtU h') hv)⟩
    refine ⟨Dt ∪ Dr, ?_, ⟨hQ Dt _ hagt hQDt, hR Dr _ hagr hRDr⟩, ?_⟩
    · intro v hv
      rcases mem_union.1 hv with h | h
      · rcases mem_insert.1 (hDtU h) with h' | h'
        · rw [h']
          exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ h')
      · exact mem_insert_of_mem (mem_union_right _ (hDrU h))
    · show tcnt r cs (Dt ∪ Dr) + rest.cnt (Dt ∪ Dr) = n
      have e1 := tcnt_congr r cs (Dt ∪ Dr) Dt (fun v hv => (hagt v hv).symm)
      have e2 := cnt_congr rest (Dt ∪ Dr) Dr (fun v hv => (hagr v hv).symm)
      rw [e1, e2, hcDt', hcDr']
      omega

/-- The four properties of a forest checked by the four values of the program. -/
def PA {V : Type*} [DecidableEq V] (near : V → Bool) (F : RF V) (D : Finset V) : Prop :=
  F.Ok near D True

/-- `PB`: every vertex of `F` is dominated, the parent of the roots is not in `D`, and no root is in `D` (value `B` of the program). -/
def PB {V : Type*} [DecidableEq V] (near : V → Bool) (F : RF V) (D : Finset V) : Prop :=
  F.Ok near D False ∧ ∀ x ∈ F.roots, x ∉ D

/-- `PC`: every vertex of `F` is dominated and the parent of the roots is not in `D` (value `C`: the minimum solution of a forest). -/
def PC {V : Type*} [DecidableEq V] (near : V → Bool) (F : RF V) (D : Finset V) : Prop :=
  F.Ok near D False

/-- `PE`: every vertex of `F` is dominated, the parent of the roots is not in `D`, and some root is in `D` (value `E`). -/
def PE {V : Type*} [DecidableEq V] (near : V → Bool) (F : RF V) (D : Finset V) : Prop :=
  F.Ok near D False ∧ ∃ x ∈ F.roots, x ∈ D

/-- The root is in `D`. -/
def Q0 {V : Type*} [DecidableEq V] (near : V → Bool) (r : V) (cs : RF V) (D : Finset V) : Prop :=
  r ∈ D ∧ PA near cs D

/-- The root is not in `D` and is dominated. -/
def Q1 {V : Type*} [DecidableEq V] (near : V → Bool) (r : V) (cs : RF V) (D : Finset V) : Prop :=
  r ∉ D ∧ cs.Ok near D False ∧ (near r = true ∨ ∃ c ∈ cs.roots, c ∈ D)

/-- The root is not in `D` and is not dominated yet. -/
def Q2 {V : Type*} [DecidableEq V] (near : V → Bool) (r : V) (cs : RF V) (D : Finset V) : Prop :=
  r ∉ D ∧ ¬ near r = true ∧ PB near cs D

/-- `PA` depends on `D` only through the vertices of the forest. -/
theorem dep_PA {V : Type*} [DecidableEq V] (near : V → Bool) (F : RF V) :
    Dep F.verts (PA near F) :=
  fun D D' h hD => ok_congr near D D' F True True h Iff.rfl hD

/-- `PB` depends on `D` only through the vertices of the forest. -/
theorem dep_PB {V : Type*} [DecidableEq V] (near : V → Bool) (F : RF V) :
    Dep F.verts (PB near F) := by
  rintro D D' h ⟨h1, h2⟩
  exact ⟨ok_congr near D D' F False False h Iff.rfl h1,
    fun x hx hxD' => h2 x hx ((h x (roots_subset F hx)).2 hxD')⟩

/-- `PC` depends on `D` only through the vertices of the forest. -/
theorem dep_PC {V : Type*} [DecidableEq V] (near : V → Bool) (F : RF V) :
    Dep F.verts (PC near F) :=
  fun D D' h hD => ok_congr near D D' F False False h Iff.rfl hD

/-- `PE` depends on `D` only through the vertices of the forest. -/
theorem dep_PE {V : Type*} [DecidableEq V] (near : V → Bool) (F : RF V) :
    Dep F.verts (PE near F) := by
  rintro D D' h ⟨h1, x, hx, hxD⟩
  exact ⟨ok_congr near D D' F False False h Iff.rfl h1,
    x, hx, (h x (roots_subset F hx)).1 hxD⟩

/-- `Q0` depends on `D` only through the vertices of the tree. -/
theorem dep_Q0 {V : Type*} [DecidableEq V] (near : V → Bool) (r : V) (cs : RF V) :
    Dep (insert r cs.verts) (Q0 near r cs) := by
  rintro D D' h ⟨h1, h2⟩
  exact ⟨(h r (mem_insert_self _ _)).1 h1,
    dep_PA near cs D D' (fun v hv => h v (mem_insert_of_mem hv)) h2⟩

/-- `Q1` depends on `D` only through the vertices of the tree. -/
theorem dep_Q1 {V : Type*} [DecidableEq V] (near : V → Bool) (r : V) (cs : RF V) :
    Dep (insert r cs.verts) (Q1 near r cs) := by
  rintro D D' h ⟨h1, h2, h3⟩
  refine ⟨fun h' => h1 ((h r (mem_insert_self _ _)).2 h'),
    ok_congr near D D' cs False False (fun v hv => h v (mem_insert_of_mem hv)) Iff.rfl h2, ?_⟩
  rcases h3 with h3 | ⟨c, hc, hcD⟩
  · exact Or.inl h3
  · exact Or.inr ⟨c, hc, (h c (mem_insert_of_mem (roots_subset cs hc))).1 hcD⟩

/-- `Q2` depends on `D` only through the vertices of the tree. -/
theorem dep_Q2 {V : Type*} [DecidableEq V] (near : V → Bool) (r : V) (cs : RF V) :
    Dep (insert r cs.verts) (Q2 near r cs) := by
  rintro D D' h ⟨h1, h2, h3⟩
  exact ⟨fun h' => h1 ((h r (mem_insert_self _ _)).2 h'), h2,
    dep_PB near cs D D' (fun v hv => h v (mem_insert_of_mem hv)) h3⟩

/-- The values `f0`, `f1`, `f2` computed by `step` from the four values of the children are the minima for `Q0`, `Q1` and `Q2`. -/
theorem tree_opts {V : Type*} [DecidableEq V] (near : V → Bool) (r : V) (cs : RF V)
    (hr : r ∉ cs.verts) (x : Agg)
    (hA : IsOptOn cs.verts cs.cnt (PA near cs) x.1)
    (hB : IsOptOn cs.verts cs.cnt (PB near cs) x.2.1)
    (hC : IsOptOn cs.verts cs.cnt (PC near cs) x.2.2.1)
    (hE : IsOptOn cs.verts cs.cnt (PE near cs) x.2.2.2) :
    IsOptOn (insert r cs.verts) (tcnt r cs) (Q0 near r cs) (tf0 x) ∧
    IsOptOn (insert r cs.verts) (tcnt r cs) (Q1 near r cs) (tf1 (near r) x) ∧
    IsOptOn (insert r cs.verts) (tcnt r cs) (Q2 near r cs) (tf2 (near r) x) := by
  refine ⟨lift_in r cs hr (PA near cs) x.1 (dep_PA near cs) hA, ?_, ?_⟩
  · by_cases hn : near r = true
    · have e : tf1 (near r) x = x.2.2.1 := by simp [tf1, hn]
      rw [e]
      refine opt_congr _ _ (fun D => r ∉ D ∧ PC near cs D) _ _ (fun D => ?_)
        (lift_out r cs hr (PC near cs) x.2.2.1 (dep_PC near cs) hC)
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, Or.inl hn⟩
      · rintro ⟨h1, h2, -⟩
        exact ⟨h1, h2⟩
    · have e : tf1 (near r) x = x.2.2.2 := by simp [tf1, hn]
      rw [e]
      refine opt_congr _ _ (fun D => r ∉ D ∧ PE near cs D) _ _ (fun D => ?_)
        (lift_out r cs hr (PE near cs) x.2.2.2 (dep_PE near cs) hE)
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, Or.inr h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, h3.resolve_left hn⟩
  · by_cases hn : near r = true
    · have e : tf2 (near r) x = none := by simp [tf2, hn]
      rw [e]
      refine opt_congr _ _ (fun _ => False) _ _ (fun D => ?_) (opt_false _ _)
      constructor
      · intro h
        exact False.elim h
      · rintro ⟨-, h, -⟩
        exact absurd hn h
    · have e : tf2 (near r) x = x.2.1 := by simp [tf2, hn]
      rw [e]
      refine opt_congr _ _ (fun D => r ∉ D ∧ PB near cs D) _ _ (fun D => ?_)
        (lift_out r cs hr (PB near cs) x.2.1 (dep_PB near cs) hB)
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hn, h2⟩
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩

/-- Decomposition of `PA` for a tree followed by a forest. -/
theorem eq_PA {V : Type*} [DecidableEq V] (near : V → Bool) (r : V) (cs rest : RF V)
    (D : Finset V) :
    PA near (RF.cons r cs rest) D ↔
      ((Q0 near r cs D ∨ Q1 near r cs D) ∨ Q2 near r cs D) ∧ PA near rest D := by
  constructor
  · rintro ⟨-, hcs, hrest⟩
    refine ⟨?_, hrest⟩
    by_cases hrD : r ∈ D
    · exact Or.inl (Or.inl ⟨hrD, (ok_prop_congr near cs D _ _ (iff_true_intro hrD)).1 hcs⟩)
    · have hcs' : cs.Ok near D False :=
        (ok_prop_congr near cs D _ _ (iff_false_intro hrD)).1 hcs
      by_cases hn : near r = true ∨ ∃ c ∈ cs.roots, c ∈ D
      · exact Or.inl (Or.inr ⟨hrD, hcs', hn⟩)
      · have h1 : ¬ near r = true := fun h => hn (Or.inl h)
        have h2 : ∀ c ∈ cs.roots, c ∉ D := fun c hc hcD => hn (Or.inr ⟨c, hc, hcD⟩)
        exact Or.inr ⟨hrD, h1, hcs', h2⟩
  · rintro ⟨(⟨hrD, h0⟩ | ⟨hrD, h1, -⟩) | ⟨hrD, -, h2, -⟩, hrest⟩
    · exact ⟨Or.inr (Or.inr (Or.inl True.intro)),
        (ok_prop_congr near cs D _ _ (iff_true_intro hrD)).2 h0, hrest⟩
    · exact ⟨Or.inr (Or.inr (Or.inl True.intro)),
        (ok_prop_congr near cs D _ _ (iff_false_intro hrD)).2 h1, hrest⟩
    · exact ⟨Or.inr (Or.inr (Or.inl True.intro)),
        (ok_prop_congr near cs D _ _ (iff_false_intro hrD)).2 h2, hrest⟩

/-- Decomposition of `PB` for a tree followed by a forest. -/
theorem eq_PB {V : Type*} [DecidableEq V] (near : V → Bool) (r : V) (cs rest : RF V)
    (D : Finset V) :
    PB near (RF.cons r cs rest) D ↔ Q1 near r cs D ∧ PB near rest D := by
  constructor
  · rintro ⟨⟨h1, hcs, hrest⟩, hroots⟩
    have hrD : r ∉ D := hroots r (mem_insert_self _ _)
    have h1' : near r = true ∨ ∃ c ∈ cs.roots, c ∈ D := by
      rcases h1 with h | h | h | h
      · exact Or.inl h
      · exact absurd h hrD
      · exact False.elim h
      · exact Or.inr h
    exact ⟨⟨hrD, (ok_prop_congr near cs D _ _ (iff_false_intro hrD)).1 hcs, h1'⟩, hrest,
      fun x hx => hroots x (mem_insert_of_mem hx)⟩
  · rintro ⟨⟨hrD, hcs, h1⟩, hrest, hroots⟩
    refine ⟨⟨?_, (ok_prop_congr near cs D _ _ (iff_false_intro hrD)).2 hcs, hrest⟩, ?_⟩
    · rcases h1 with h | ⟨c, hc, hcD⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr ⟨c, hc, hcD⟩))
    · intro x hx
      rcases mem_insert.1 hx with h | hx'
      · rw [h]
        exact hrD
      · exact hroots x hx'

/-- Decomposition of `PC` for a tree followed by a forest. -/
theorem eq_PC {V : Type*} [DecidableEq V] (near : V → Bool) (r : V) (cs rest : RF V)
    (D : Finset V) :
    PC near (RF.cons r cs rest) D ↔ (Q0 near r cs D ∨ Q1 near r cs D) ∧ PC near rest D := by
  constructor
  · rintro ⟨h1, hcs, hrest⟩
    refine ⟨?_, hrest⟩
    by_cases hrD : r ∈ D
    · exact Or.inl ⟨hrD, (ok_prop_congr near cs D _ _ (iff_true_intro hrD)).1 hcs⟩
    · refine Or.inr ⟨hrD, (ok_prop_congr near cs D _ _ (iff_false_intro hrD)).1 hcs, ?_⟩
      rcases h1 with h | h | h | h
      · exact Or.inl h
      · exact absurd h hrD
      · exact False.elim h
      · exact Or.inr h
  · rintro ⟨hq, hrest⟩
    rcases hq with ⟨hrD, h0⟩ | ⟨hrD, h1, h2⟩
    · exact ⟨Or.inr (Or.inl hrD), (ok_prop_congr near cs D _ _ (iff_true_intro hrD)).2 h0,
        hrest⟩
    · refine ⟨?_, (ok_prop_congr near cs D _ _ (iff_false_intro hrD)).2 h1, hrest⟩
      rcases h2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))

/-- Decomposition of `PE` for a tree followed by a forest. -/
theorem eq_PE {V : Type*} [DecidableEq V] (near : V → Bool) (r : V) (cs rest : RF V)
    (D : Finset V) :
    PE near (RF.cons r cs rest) D ↔
      (Q0 near r cs D ∧ PC near rest D) ∨ (Q1 near r cs D ∧ PE near rest D) := by
  constructor
  · rintro ⟨⟨h1, hcs, hrest⟩, x, hx, hxD⟩
    by_cases hrD : r ∈ D
    · exact Or.inl ⟨⟨hrD, (ok_prop_congr near cs D _ _ (iff_true_intro hrD)).1 hcs⟩, hrest⟩
    · have h1' : near r = true ∨ ∃ c ∈ cs.roots, c ∈ D := by
        rcases h1 with h | h | h | h
        · exact Or.inl h
        · exact absurd h hrD
        · exact False.elim h
        · exact Or.inr h
      rcases mem_insert.1 hx with h | hx'
      · exact absurd (by rw [← h]; exact hxD) hrD
      · exact Or.inr ⟨⟨hrD, (ok_prop_congr near cs D _ _ (iff_false_intro hrD)).1 hcs, h1'⟩,
          hrest, x, hx', hxD⟩
  · rintro (⟨⟨hrD, h0⟩, hrest⟩ | ⟨⟨hrD, h1, h2⟩, hrest, x, hx, hxD⟩)
    · exact ⟨⟨Or.inr (Or.inl hrD),
        (ok_prop_congr near cs D _ _ (iff_true_intro hrD)).2 h0, hrest⟩,
        r, mem_insert_self _ _, hrD⟩
    · refine ⟨⟨?_, (ok_prop_congr near cs D _ _ (iff_false_intro hrD)).2 h1, hrest⟩,
        x, mem_insert_of_mem hx, hxD⟩
      rcases h2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))

/-- The four values of the program are the minima of the four properties. -/
theorem agg_correct {V : Type*} [DecidableEq V] (near : V → Bool) :
    ∀ F : RF V, F.Distinct →
      IsOptOn F.verts F.cnt (PA near F) (agg near F).1 ∧
      IsOptOn F.verts F.cnt (PB near F) (agg near F).2.1 ∧
      IsOptOn F.verts F.cnt (PC near F) (agg near F).2.2.1 ∧
      IsOptOn F.verts F.cnt (PE near F) (agg near F).2.2.2 := by
  intro F
  induction F with
  | nil =>
    intro _
    have hroots : ∀ x, x ∉ (RF.nil : RF V).roots := fun x hx => by simp [RF.roots] at hx
    have hsome : ∀ P : Finset V → Prop, P ∅ →
        IsOptOn (RF.nil : RF V).verts (RF.nil : RF V).cnt P (some 0) := by
      intro P hP
      refine ⟨fun D _ _ => ⟨0, rfl, Nat.zero_le _⟩, fun n hn => ?_⟩
      have h0 : n = 0 := (Option.some.inj hn).symm
      subst h0
      exact ⟨∅, Finset.empty_subset _, hP, rfl⟩
    refine ⟨hsome (PA near RF.nil) True.intro,
      hsome (PB near RF.nil) ⟨True.intro, fun x hx => absurd hx (hroots x)⟩,
      hsome (PC near RF.nil) True.intro, ?_⟩
    refine ⟨fun D _ h => ?_, fun n hn => ?_⟩
    · obtain ⟨-, x, hx, -⟩ := h
      exact absurd hx (hroots x)
    · have hn' : (none : Option ℕ) = some n := hn
      cases hn'
  | cons r cs rest ihc ihr =>
    intro hnd
    have hnd0 := hnd
    obtain ⟨hr1, -, -, hdc, hdr⟩ := hnd
    obtain ⟨hA, hB, hC, hE⟩ := ihc hdc
    obtain ⟨hA', hB', hC', hE'⟩ := ihr hdr
    obtain ⟨t0, t1, t2⟩ := tree_opts near r cs hr1 (agg near cs) hA hB hC hE
    have d0 := dep_Q0 near r cs
    have d1 := dep_Q1 near r cs
    have d2 := dep_Q2 near r cs
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine opt_congr _ _
        (fun D => ((Q0 near r cs D ∨ Q1 near r cs D) ∨ Q2 near r cs D) ∧ PA near rest D) _ _
        (fun D => (eq_PA near r cs rest D).symm) ?_
      exact comp_opt r cs rest hnd0
        (fun D => (Q0 near r cs D ∨ Q1 near r cs D) ∨ Q2 near r cs D) (PA near rest) _ _
        (dep_or _ _ _ (dep_or _ _ _ d0 d1) d2) (dep_PA near rest)
        (opt_or _ _ _ _ _ _ (opt_or _ _ _ _ _ _ t0 t1) t2) hA'
    · refine opt_congr _ _ (fun D => Q1 near r cs D ∧ PB near rest D) _ _
        (fun D => (eq_PB near r cs rest D).symm) ?_
      exact comp_opt r cs rest hnd0 (Q1 near r cs) (PB near rest) _ _ d1 (dep_PB near rest)
        t1 hB'
    · refine opt_congr _ _ (fun D => (Q0 near r cs D ∨ Q1 near r cs D) ∧ PC near rest D) _ _
        (fun D => (eq_PC near r cs rest D).symm) ?_
      exact comp_opt r cs rest hnd0 (fun D => Q0 near r cs D ∨ Q1 near r cs D) (PC near rest)
        _ _ (dep_or _ _ _ d0 d1) (dep_PC near rest) (opt_or _ _ _ _ _ _ t0 t1) hC'
    · refine opt_congr _ _
        (fun D => (Q0 near r cs D ∧ PC near rest D) ∨ (Q1 near r cs D ∧ PE near rest D)) _ _
        (fun D => (eq_PE near r cs rest D).symm) ?_
      exact opt_or _ _ _ _ _ _
        (comp_opt r cs rest hnd0 (Q0 near r cs) (PC near rest) _ _ d0 (dep_PC near rest)
          t0 hC')
        (comp_opt r cs rest hnd0 (Q1 near r cs) (PE near rest) _ _ d1 (dep_PE near rest)
          t1 hE')

/-- `F` is a rooted forest of the graph `G - X`: its vertices are the vertices outside `X`, its
parent-child pairs are edges of `G`, and every edge of `G` between vertices outside `X` is one of
them. -/
structure IsRooted {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (F : RF V) : Prop where
  /-- The vertices of `F` are pairwise distinct. -/
  distinct : F.Distinct
  /-- The vertices of `F` are exactly the vertices outside `X`. -/
  mem : ∀ v, v ∈ F.verts ↔ v ∉ X
  /-- A parent and its child are adjacent in `G`. -/
  par : ∀ u v, F.Par u v → G.Adj u v
  /-- Every edge of `G` between vertices outside `X` joins a vertex to its parent. -/
  adj : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → F.Par u v ∨ F.Par v u

/-- `Ok` as a statement about every vertex: it is dominated by `near`, by itself, by the parent of a root when `p`, by a child or by its parent. -/
theorem ok_iff {V : Type*} [DecidableEq V] (near : V → Bool) :
    ∀ F : RF V, F.Distinct → ∀ (D : Finset V) (p : Prop),
      F.Ok near D p ↔ ∀ v ∈ F.verts,
        near v = true ∨ v ∈ D ∨ (p ∧ v ∈ F.roots) ∨ ∃ u ∈ D, F.Par u v ∨ F.Par v u := by
  intro F
  induction F with
  | nil =>
    intro _ D p
    constructor
    · intro _ v hv
      exact absurd hv (by simp [RF.verts])
    · intro _
      exact True.intro
  | cons r cs rest ihc ihr =>
    intro hnd D p
    obtain ⟨hr1, hr2, hdis, hdc, hdr⟩ := hnd
    have hcs_rest : ∀ v ∈ cs.verts, v ∉ rest.verts :=
      fun v hv hv' => Finset.disjoint_left.1 hdis hv hv'
    have IHc := ihc hdc D (r ∈ D)
    have IHr := ihr hdr D p
    constructor
    · rintro ⟨h1, hcs, hrest⟩ v hv
      have hc := IHc.1 hcs
      have hrr := IHr.1 hrest
      rcases mem_insert.1 hv with hvr | hv'
      · rw [hvr]
        rcases h1 with h | h | h | ⟨c, hc', hcD⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨h, mem_insert_self _ _⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨c, hcD, Or.inr (Or.inl ⟨rfl, hc'⟩)⟩))
      · rcases mem_union.1 hv' with hvc | hvr'
        · rcases hc v hvc with h | h | ⟨hrD, hvroot⟩ | ⟨u, huD, hu⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr ⟨r, hrD, Or.inl (Or.inl ⟨rfl, hvroot⟩)⟩))
          · rcases hu with hu | hu
            · exact Or.inr (Or.inr (Or.inr ⟨u, huD, Or.inl (Or.inr (Or.inl hu))⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨u, huD, Or.inr (Or.inr (Or.inl hu))⟩))
        · rcases hrr v hvr' with h | h | ⟨hp, hvroot⟩ | ⟨u, huD, hu⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl ⟨hp, mem_insert_of_mem hvroot⟩))
          · rcases hu with hu | hu
            · exact Or.inr (Or.inr (Or.inr ⟨u, huD, Or.inl (Or.inr (Or.inr hu))⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨u, huD, Or.inr (Or.inr (Or.inr hu))⟩))
    · intro H
      have H_r := H r (mem_insert_self _ _)
      refine ⟨?_, IHc.2 ?_, IHr.2 ?_⟩
      · rcases H_r with h | h | ⟨hp, -⟩ | ⟨u, huD, hu⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl hp))
        · rcases hu with hu | hu
          · exfalso
            rcases hu with ⟨-, hrc⟩ | hu' | hu'
            · exact hr1 (roots_subset cs hrc)
            · exact hr1 (par_mem cs u r hu').2
            · exact hr2 (par_mem rest u r hu').2
          · rcases hu with ⟨-, huc⟩ | hu' | hu'
            · exact Or.inr (Or.inr (Or.inr ⟨u, huc, huD⟩))
            · exact absurd (par_mem cs r u hu').1 hr1
            · exact absurd (par_mem rest r u hu').1 hr2
      · intro v hv
        have hvT : v ∈ (RF.cons r cs rest).verts := mem_insert_of_mem (mem_union_left _ hv)
        have hvr : v ≠ r := fun h => hr1 (by rw [← h]; exact hv)
        rcases H v hvT with h | h | ⟨-, hvroots⟩ | ⟨u, huD, hu⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exfalso
          rcases mem_insert.1 hvroots with h' | h'
          · exact hvr h'
          · exact hcs_rest v hv (roots_subset rest h')
        · rcases hu with hu | hu
          · rcases hu with ⟨hur, hvc⟩ | hu' | hu'
            · exact Or.inr (Or.inr (Or.inl ⟨by rw [← hur]; exact huD, hvc⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨u, huD, Or.inl hu'⟩))
            · exact absurd (par_mem rest u v hu').2 (hcs_rest v hv)
          · rcases hu with ⟨hvr', -⟩ | hu' | hu'
            · exact absurd hvr' hvr
            · exact Or.inr (Or.inr (Or.inr ⟨u, huD, Or.inr hu'⟩))
            · exact absurd (par_mem rest v u hu').1 (hcs_rest v hv)
      · intro v hv
        have hvT : v ∈ (RF.cons r cs rest).verts := mem_insert_of_mem (mem_union_right _ hv)
        have hvr : v ≠ r := fun h => hr2 (by rw [← h]; exact hv)
        rcases H v hvT with h | h | ⟨hp, hvroots⟩ | ⟨u, huD, hu⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · rcases mem_insert.1 hvroots with h' | h'
          · exact absurd h' hvr
          · exact Or.inr (Or.inr (Or.inl ⟨hp, h'⟩))
        · rcases hu with hu | hu
          · rcases hu with ⟨-, hvc⟩ | hu' | hu'
            · exact absurd (roots_subset cs hvc) (fun hc => hcs_rest v hc hv)
            · exact absurd (par_mem cs u v hu').2 (fun hc => hcs_rest v hc hv)
            · exact Or.inr (Or.inr (Or.inr ⟨u, huD, Or.inl hu'⟩))
          · rcases hu with ⟨hvr', -⟩ | hu' | hu'
            · exact absurd hvr' hvr
            · exact absurd (par_mem cs v u hu').1 (fun hc => hcs_rest v hc hv)
            · exact Or.inr (Or.inr (Or.inr ⟨u, huD, Or.inr hu'⟩))

/-- For a rooted forest of `G - X` and the set `I` of the choice, `D ⊆ V(G - X)` is a solution of
the forest part exactly when it passes the check `Ok` of the program, `near v` being the
property that `v` has a neighbour in `I`. -/
theorem forestPart_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I : Finset V)
    (F : RF V) (near : V → Bool) (hF : IsRooted G X F)
    (hnear : ∀ v, near v = true ↔ ∃ x ∈ I, G.Adj x v) (D : Finset V) (hD : D ⊆ F.verts) :
    ForestPart G X I D ↔ F.Ok near D False := by
  rw [ok_iff near F hF.distinct D False]
  constructor
  · rintro ⟨hDX, hdom⟩ v hv
    have hvX : v ∉ X := (hF.mem v).1 hv
    by_cases hnv : near v = true
    · exact Or.inl hnv
    · have hno : ∀ x ∈ I, ¬ G.Adj x v := fun x hx hadj => hnv ((hnear v).2 ⟨x, hx, hadj⟩)
      rcases hdom v hvX hno with h | ⟨u, huD, hadj⟩
      · exact Or.inr (Or.inl h)
      · have huX : u ∉ X := hDX u huD
        exact Or.inr (Or.inr (Or.inr ⟨u, huD, hF.adj u v hadj huX hvX⟩))
  · intro H
    refine ⟨fun v hv => (hF.mem v).1 (hD hv), ?_⟩
    intro v hvX hno
    have hv : v ∈ F.verts := (hF.mem v).2 hvX
    rcases H v hv with h | h | ⟨hp, -⟩ | ⟨u, huD, hu⟩
    · obtain ⟨x, hx, hadj⟩ := (hnear v).1 h
      exact absurd hadj (hno x hx)
    · exact Or.inl h
    · exact False.elim hp
    · rcases hu with hu | hu
      · exact Or.inr ⟨u, huD, hF.par u v hu⟩
      · exact Or.inr ⟨u, huD, (hF.par v u hu).symm⟩

/-- The program computes the size of a minimum solution of the forest part: its value `C` is the
size of a minimum solution `D` (`IsMinForestPart`), and is at most the size of every solution. -/
theorem dp_minimum {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I : Finset V)
    (F : RF V) (near : V → Bool) (hF : IsRooted G X F)
    (hnear : ∀ v, near v = true ↔ ∃ x ∈ I, G.Adj x v) :
    ∃ k, (agg near F).2.2.1 = some k ∧ (∃ D, IsMinForestPart G X I D ∧ D.card = k) ∧
      ∀ D', ForestPart G X I D' → k ≤ D'.card := by
  obtain ⟨-, -, hC, -⟩ := agg_correct near F hF.distinct
  have hsub : ∀ D', ForestPart G X I D' → D' ⊆ F.verts :=
    fun D' hD' v hv => (hF.mem v).2 (hD'.1 v hv)
  have hfull : ForestPart G X I F.verts :=
    ⟨fun v hv => (hF.mem v).1 hv, fun v hvX _ => Or.inl ((hF.mem v).2 hvX)⟩
  have hlow : ∀ D', ForestPart G X I D' → ∃ n, (agg near F).2.2.1 = some n ∧ n ≤ D'.card := by
    intro D' hD'
    obtain ⟨n, hn, hle⟩ := hC.1 D' (hsub D' hD')
      ((forestPart_iff G X I F near hF hnear D' (hsub D' hD')).1 hD')
    refine ⟨n, hn, ?_⟩
    rw [← RF.cnt_eq_card F hF.distinct D' (hsub D' hD')]
    exact hle
  obtain ⟨k, hk, -⟩ := hlow F.verts hfull
  have hmin : ∀ D', ForestPart G X I D' → k ≤ D'.card := by
    intro D' hD'
    obtain ⟨n, hn, hle⟩ := hlow D' hD'
    have hkn : k = n := Option.some.inj (hk.symm.trans hn)
    omega
  refine ⟨k, hk, ?_, hmin⟩
  obtain ⟨D, hDU, hPD, hcD⟩ := hC.2 k hk
  have hfp : ForestPart G X I D := (forestPart_iff G X I F near hF hnear D hDU).2 hPD
  have hcard : D.card = k := by
    rw [← RF.cnt_eq_card F hF.distinct D hDU]
    exact hcD
  refine ⟨D, ⟨hfp, fun D' hD' => ?_⟩, hcard⟩
  rw [hcard]
  exact hmin D' hD'

/-- The program makes `2 |V(G - X)| + 1` calls, each a constant number of additions and minima:
its work is linear in the number of vertices of the forest. -/
theorem dp_calls {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (F : RF V)
    (hF : IsRooted G X F) : F.calls = 2 * F.verts.card + 1 := by
  rw [RF.calls_eq, RF.size_eq_card F hF.distinct]

end Vega

/-!
# Adjacency-list costs of `near`, `P_I` and `S_I`

The vertices adjacent to a set are marked by reading its adjacency lists; the cost of the scan is
the number of adjacency entries read, that is the sum of the degrees.
-/

namespace Vega

open Finset

/-- The vertices that have a neighbour in `I`, obtained by reading the adjacency lists of `I`. -/
def markNear {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) : Finset V :=
  I.biUnion (fun x => G.neighborFinset x)

/-- Number of adjacency entries read to compute `markNear G I`. -/
def scanCost {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) : ℕ :=
  ∑ x ∈ I, G.degree x

/-- A vertex is marked exactly when it has a neighbour in `I`. -/
theorem mem_markNear {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (v : V) :
    v ∈ markNear G I ↔ ∃ x ∈ I, G.Adj x v := by
  unfold markNear
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, hv⟩
    exact ⟨x, hx, (SimpleGraph.mem_neighborFinset G x v).1 hv⟩
  · rintro ⟨x, hx, hv⟩
    exact ⟨x, hx, (SimpleGraph.mem_neighborFinset G x v).2 hv⟩

/-- A scan reads at most `2m` adjacency entries. -/
theorem scanCost_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    scanCost G I ≤ 2 * G.edgeFinset.card := by
  unfold scanCost
  calc ∑ x ∈ I, G.degree x ≤ ∑ x, G.degree x :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ I)
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

/-- The number of marked vertices is at most the cost of the scan. -/
theorem markNear_card_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    (markNear G I).card ≤ scanCost G I := by
  unfold markNear scanCost
  refine le_trans Finset.card_biUnion_le ?_
  refine Finset.sum_le_sum ?_
  intro x _
  rw [SimpleGraph.card_neighborFinset_eq_degree]

/-- The pending set computed from the marks of `I` and of `D`. -/
def pendingOf {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X I D : Finset V) : Finset V :=
  X.filter (fun x => x ∉ I ∧ x ∉ markNear G I ∧ x ∉ markNear G D)

/-- The pending set computed from the marks is the pending set of the paper. -/
theorem pendingOf_isPending {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X I D : Finset V) :
    IsPending G X I D (pendingOf G X I D) := by
  intro x
  unfold pendingOf
  rw [Finset.mem_filter, mem_markNear, mem_markNear]
  constructor
  · rintro ⟨hx, hI, hn1, hn2⟩
    refine ⟨hx, hI, ?_, ?_⟩
    · intro y hy hadj
      exact hn1 ⟨y, hy, hadj⟩
    · intro u hu hadj
      exact hn2 ⟨u, hu, hadj⟩
  · rintro ⟨hx, hI, h1, h2⟩
    refine ⟨hx, hI, ?_, ?_⟩
    · rintro ⟨y, hy, hadj⟩
      exact h1 y hy hadj
    · rintro ⟨u, hu, hadj⟩
      exact h2 u hu hadj

/-- Total number of elementary steps to compute `near` for `I` and `D`, `P_I` and `S_I`:
two scans, one pass over `X` and the assembly of `S_I`. -/
def buildCost {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X I D : Finset V) : ℕ :=
  scanCost G I + scanCost G D + X.card + (I ∪ D ∪ pendingOf G X I D).card

/-- Computing `near`, `P_I` and `S_I` from the adjacency lists takes at most `4m + 2n` steps. -/
theorem buildCost_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X I D : Finset V) :
    buildCost G X I D ≤ 4 * G.edgeFinset.card + 2 * Fintype.card V := by
  unfold buildCost
  have h1 := scanCost_le G I
  have h2 := scanCost_le G D
  have h3 : X.card ≤ Fintype.card V := Finset.card_le_univ X
  have h4 : (I ∪ D ∪ pendingOf G X I D).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

end Vega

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

/-!
# The strategy `c0` of Furones

`c0` takes the part `I ⊆ X` of the solution inside the modulator from a family `K` of choices (the
whole modulator, the empty set, and the intersections of `X` with the sets of the other
strategies) and keeps the smallest set `I ∪ D ∪ P` (`IsC0Output`); the subsets of `X` are not
enumerated. Its output is a dominating set (`c0_isDominating`). When `X ∈ K` it has at most
`|C| + |X|` vertices for every dominating set `C` (`c0_additive`), hence at most `(1 + ε)|C|` when
`|X| ≤ ε|C|` (`c0_one_plus_eps`, `c0_ratio`); when `C ∩ X ∈ K` it has at most
`|C| + |X \ (C ∩ X)|` vertices (`c0_guided`); on a forest (`X = ∅`) it is minimum
(`c0_forest_optimal`).
-/

namespace Vega

open Finset


/-- `T` is the output of `c0` for the family `K` of choices: the set of a choice `I ∈ K` of
smallest size among the choices of `K`. -/
def IsC0Output {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V)) (I D P T : Finset V) :
    Prop :=
  I ∈ K ∧ IsChoiceOutput G X I D P T ∧
    ∀ I' D' P' T', I' ∈ K → IsChoiceOutput G X I' D' P' T' → T.card ≤ T'.card

/-- The output of `c0` is a dominating set of `G`. -/
theorem c0_isDominating {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T : Finset V) (h : IsC0Output G X K I D P T) : IsDominating G T :=
  choiceOutput_isDominating G X I D P T h.2.1

/-- When `X ∈ K`, the output of `c0` has at most `|C| + |X|` vertices, for every dominating
set `C`. -/
theorem c0_additive {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K) (hC : IsDominating G C) :
    T.card ≤ C.card + X.card := by
  obtain ⟨D', P', T', hout⟩ := exists_choiceOutput G X X (C \ X) (Finset.Subset.refl X)
    (forestPart_all_of_dominating G X C hC)
  have h1 := h.2.2 X D' P' T' hX hout
  have h2 := choice_all_card_le G X C D' P' T' hC hout
  omega

/-- When `C ∩ X ∈ K`, the output of `c0` has at most `|C| + |X \ (C ∩ X)|` vertices. -/
theorem c0_guided {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hI : C ∩ X ∈ K)
    (hC : IsDominating G C) : T.card ≤ C.card + (X \ (C ∩ X)).card := by
  obtain ⟨D', P', T', hout⟩ := exists_choiceOutput G X (C ∩ X) (C \ X) inter_subset_right
    (forestPart_of_dominating G X C hC)
  have h1 := h.2.2 (C ∩ X) D' P' T' hI hout
  have h2 := choice_card_le G X C (C ∩ X) D' P' T' hC rfl hout
  omega

/-- On a forest (`X = ∅`), the output of `c0` has at most `|C|` vertices for every dominating
set `C`, so it is a minimum dominating set. -/
theorem c0_forest_optimal {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hXe : X = ∅) (hX : X ∈ K)
    (hC : IsDominating G C) : T.card ≤ C.card := by
  have h1 := c0_additive G X K I D P T C h hX hC
  have h2 : X.card = 0 := by rw [hXe, Finset.card_empty]
  omega

/-- A modulator of at most `ε|C|` vertices gives at most `(1 + ε)|C|`. -/
theorem c0_one_plus_eps {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (ε : ℚ) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsDominating G C) (hXC : (X.card : ℚ) ≤ ε * C.card) :
    (T.card : ℚ) ≤ (1 + ε) * C.card := by
  have h1 : (T.card : ℚ) ≤ C.card + X.card := by
    exact_mod_cast c0_additive G X K I D P T C h hX hC
  linarith

/-- Ratio form, for `|C| > 0`. -/
theorem c0_ratio {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsDominating G C) (hpos : 0 < C.card) :
    (T.card : ℚ) ≤ (1 + (X.card : ℚ) / C.card) * C.card := by
  have h1 : (T.card : ℚ) ≤ C.card + X.card := by
    exact_mod_cast c0_additive G X K I D P T C h hX hC
  have hc : (0 : ℚ) < C.card := by exact_mod_cast hpos
  have : (1 + (X.card : ℚ) / C.card) * C.card = C.card + X.card := by
    field_simp
  linarith

end Vega

/-!
# The Furones output

The Furones output `S` is the smallest valid candidate, so it is a dominating set with at most as many
vertices as the output `T` of `c0`. It therefore inherits every bound of `c0`.
-/

namespace Vega

open Finset


/-- When `X ∈ K`, a dominating set no larger than the output of `c0`, such as the Furones output,
has at most `|C| + |X|` vertices for every dominating set `C`. -/
theorem furones_additive {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C) :
    IsDominating G S ∧ S.card ≤ C.card + X.card :=
  ⟨hS, hle.trans (c0_additive G X K I D P T C h hX hC)⟩

/-- When `C ∩ X ∈ K`, the same set has at most `|C| + |X \ (C ∩ X)|` vertices. -/
theorem furones_guided {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S C : Finset V) (h : IsC0Output G X K I D P T) (hI : C ∩ X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C) :
    IsDominating G S ∧ S.card ≤ C.card + (X \ (C ∩ X)).card :=
  ⟨hS, hle.trans (c0_guided G X K I D P T C h hI hC)⟩

/-- The same set has at most `(1 + ε)|C|` vertices when `|X| ≤ ε|C|`. -/
theorem furones_one_plus_eps {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S C : Finset V) (ε : ℚ) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hle : S.card ≤ T.card) (hC : IsDominating G C) (hXC : (X.card : ℚ) ≤ ε * C.card) :
    (S.card : ℚ) ≤ (1 + ε) * C.card := by
  have h1 : (T.card : ℚ) ≤ (1 + ε) * C.card := c0_one_plus_eps G X K I D P T C ε h hX hC hXC
  have h2 : (S.card : ℚ) ≤ T.card := by exact_mod_cast hle
  linarith

/-- On a forest (`X = ∅`), a dominating set no larger than the output of `c0`, such as the Furones
output, is a minimum dominating set. -/
theorem furones_forest_optimal {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S : Finset V) (h : IsC0Output G X K I D P T) (hXe : X = ∅) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) :
    IsDominating G S ∧ ∀ C, IsDominating G C → S.card ≤ C.card :=
  ⟨hS, fun C hC => hle.trans (c0_forest_optimal G X K I D P T C h hXe hX hC)⟩

end Vega

/-!
# Checks of the car scripts

`check_sandwich`, `check_forest_exact`, `check_family_le` and `check_row` are the statements that
`car_almost_tree.py` verifies on every graph: they hold for every graph and every family of choices.
`BestOnHalf` states that a strategy attains the smallest size on at least half of the rows of the
table of `run_strategy_winners.py`.
-/

namespace Vega

open Finset


/-- `C` is a minimum dominating set of `G`. -/
def IsMinimumDominating {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Finset V) : Prop :=
  IsDominating G C ∧ ∀ C', IsDominating G C' → C.card ≤ C'.card

/-- When `X ∈ K`, the output of `c0` has between `γ(G)` and `γ(G) + |X|` vertices. -/
theorem check_sandwich {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsMinimumDominating G C) : C.card ≤ T.card ∧ T.card ≤ C.card + X.card :=
  ⟨hC.2 T (c0_isDominating G X K I D P T h), c0_additive G X K I D P T C h hX hC.1⟩

/-- When `X = ∅`, the output of `c0` has exactly `γ(G)` vertices. -/
theorem check_forest_exact {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hXe : X = ∅) (hX : X ∈ K)
    (hC : IsMinimumDominating G C) : T.card = C.card := by
  obtain ⟨h1, h2⟩ := check_sandwich G X K I D P T C h hX hC
  have h3 : X.card = 0 := by rw [hXe, Finset.card_empty]
  omega

/-- A larger family of choices gives an output that is no larger. -/
theorem check_family_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K K' : Set (Finset V))
    (I D P T I' D' P' T' : Finset V) (h : IsC0Output G X K I D P T)
    (h' : IsC0Output G X K' I' D' P' T') (hK : K ⊆ K') : T'.card ≤ T.card :=
  h'.2.2 I D P T (hK h.1) h.2.1

end Vega

/-!
# A modulator of `⌊√n⌋` vertices

For a graph with `n` vertices and a feedback vertex set `X` with `|X| ≤ ⌊√n⌋` (`Nat.sqrt n`), a
dominating set `S` no larger than the output of `c0` has at most `|C| + ⌊√n⌋` vertices for every
dominating set `C` (`furones_sqrt_additive`), and at most `⌊√n⌋ |C|` vertices when `|C| ≥ 2` and
`⌊√n⌋ ≥ 2` (`furones_sqrt_ratio`). `SqrtRow.Holds` collects these statements for a row of
`car_sqrt.csv` (`sqrt_row`). `IsPadded` describes the padded graphs of the paper (a modulator
joined to nothing outside it, and a star): for `I = X` and for `I = ∅`, the set built by `c0`
has `|X| + 1` vertices (`padded_c0_card`), so the ratio is `(|X| + 1)/2` when the optimum is `2`
(`padded_ratio`). The last definitions are the measured results of `car_sqrt.py` and
`car_sqrt_time.py` as propositions about the rows of the output files; they are not proved here.
-/

namespace Vega

open Finset


/-- `c + s ≤ s c` for `c, s ≥ 2`. -/
theorem sqrt_add_le_mul (c s : ℕ) (hc : 2 ≤ c) (hs : 2 ≤ s) : c + s ≤ s * c := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hs
  nlinarith [Nat.zero_le (a * b)]

/-- With `|X| ≤ ⌊√n⌋`, a dominating set no larger than the output of `c0` has at most `|C| + ⌊√n⌋`
vertices. -/
theorem furones_sqrt_additive {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S C : Finset V) (n : ℕ) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C)
    (hn : X.card ≤ Nat.sqrt n) : S.card ≤ C.card + Nat.sqrt n := by
  have h1 := (furones_additive G X K I D P T S C h hX hS hle hC).2
  omega

/-- With `|X| ≤ ⌊√n⌋ ≥ 2` and `|C| ≥ 2`, the same set has at most `⌊√n⌋ |C|` vertices. -/
theorem furones_sqrt_ratio {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S C : Finset V) (n : ℕ) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C)
    (hn : X.card ≤ Nat.sqrt n) (hs : 2 ≤ Nat.sqrt n) (hc : 2 ≤ C.card) :
    S.card ≤ Nat.sqrt n * C.card :=
  (furones_sqrt_additive G X K I D P T S C n h hX hS hle hC hn).trans
    (sqrt_add_le_mul C.card (Nat.sqrt n) hc hs)

/-- The padded graphs: no edge joins `X` to a vertex outside `X`, and the vertices outside `X` form a
star with centre `c` (every vertex outside `X` other than `c` is adjacent to `c`, and no two of
them are adjacent). -/
structure IsPadded {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) : Prop where
  /-- The centre of the star is not in the modulator. -/
  centre_not_mem : c ∉ X
  /-- Every vertex outside the modulator is the centre or adjacent to it. -/
  star : ∀ v, v ∉ X → v = c ∨ G.Adj c v
  /-- No edge joins the modulator to a vertex outside it. -/
  disjoint : ∀ x ∈ X, ∀ v, v ∉ X → ¬ G.Adj x v
  /-- Two vertices outside the modulator other than the centre are not adjacent. -/
  leaves : ∀ u v, u ∉ X → v ∉ X → u ≠ c → v ≠ c → ¬ G.Adj u v

/-- On a padded graph, the set built by `c0` for `I = X` or `I = ∅` has `|X| + 1` vertices. -/
theorem padded_c0_card {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (I D P T : Finset V)
    (hp : IsPadded G X c) (hI : I = X ∨ I = ∅) (h : IsChoiceOutput G X I D P T) :
    T.card = X.card + 1 := by
  obtain ⟨hIX, ⟨hDf, hmin⟩, hP, hT⟩ := h
  have hc : ForestPart G X I {c} := by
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
  have h1 : D.card ≤ 1 := by simpa using hmin {c} hc
  have hdom := hDf.2 c hp.centre_not_mem
    (fun x hx => hp.disjoint x (hIX hx) c hp.centre_not_mem)
  have h2 : 1 ≤ D.card := by
    rcases hdom with h | ⟨u, hu, _⟩
    · exact Finset.card_pos.2 ⟨c, h⟩
    · exact Finset.card_pos.2 ⟨u, hu⟩
  have hdisj : Disjoint X D := Finset.disjoint_left.2 (fun a haX haD => hDf.1 a haD haX)
  rcases hI with hI | hI
  · have hPe : P = ∅ := by
      ext x
      constructor
      · intro hx
        have hx' := (hP x).1 hx
        exact absurd (show x ∈ I by rw [hI]; exact hx'.1) hx'.2.1
      · intro hx
        exact absurd hx (by simp)
    rw [hT, hPe, hI, Finset.union_empty, Finset.card_union_of_disjoint hdisj]
    omega
  · have hPe : P = X := by
      ext x
      constructor
      · intro hx
        exact ((hP x).1 hx).1
      · intro hx
        exact (hP x).2 ⟨hx, by rw [hI]; simp, by rw [hI]; simp,
          fun u hu hadj => hp.disjoint x hx u (hDf.1 u hu) hadj.symm⟩
    rw [hT, hPe, hI, Finset.empty_union, Finset.union_comm D X,
      Finset.card_union_of_disjoint hdisj]
    omega

end Vega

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

/-!
# The reduction of Proposition `prop:hard`

The padded graph `G'` of the proof is the union of a graph `H` on `X` and a star with centre `c`
(`IsPadded`). The file proves

* `padded_gamma`: `γ(G') = γ_X + 1`, where `γ_X` is the least size of a subset of `X` dominating `X`;
* `padded_ratio_transfer`: a dominating set of `G'` with at most `ρ (γ_X + 1)` vertices gives a
  subset of `X` dominating `X` with at most `(2ρ - 1) γ_X` vertices;
* `hardness_size_bounds` and `hardness_log_bound`: for `n' = max(⌈m^{1/δ}⌉, m + 2)` one has
  `m ≤ n'^δ`, `n' ≤ 2 m^{1/δ}` and `δ ln(n'/2) ≤ ln m`;
* `hardness_ratio_chain`: `2ρ - 1 ≤ (1 - ε) δ ln(n'/2)` implies `2ρ - 1 ≤ (1 - ε) ln m`.

The NP-hardness of the minimum dominating set and the theorem of Dinur and Steurer are not in
Mathlib and are not formalized.
-/

namespace Vega

/-- A dominating set of a padded graph restricts to a subset of `X` that dominates `X`, and it
contains a vertex outside `X`. -/
theorem padded_restrict {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (S : Finset V)
    (hp : IsPadded G X c) (hS : IsDominating G S) :
    IsXDominating G X (S ∩ X) ∧ (S \ X).Nonempty := by
  constructor
  · refine ⟨Finset.inter_subset_right, ?_⟩
    intro x hx
    rcases hS x with h | ⟨u, hu, hadj⟩
    · exact Or.inl (Finset.mem_inter.2 ⟨h, hx⟩)
    · refine Or.inr ⟨u, Finset.mem_inter.2 ⟨hu, ?_⟩, hadj⟩
      by_contra hux
      exact hp.disjoint x hx u hux hadj.symm
  · rcases hS c with h | ⟨u, hu, hadj⟩
    · exact ⟨c, Finset.mem_sdiff.2 ⟨h, hp.centre_not_mem⟩⟩
    · refine ⟨u, Finset.mem_sdiff.2 ⟨hu, ?_⟩⟩
      intro hux
      exact hp.disjoint u hux c hp.centre_not_mem hadj

/-- On a padded graph the minimum dominating sets have `γ_X + 1` vertices; no bound on the number
of vertices is needed. -/
theorem padded_gamma {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (J : Finset V)
    (hp : IsPadded G X c) (hJ : IsMinXDominating G X J) :
    IsMinimumDominating G (insert c J) ∧ (insert c J).card = J.card + 1 := by
  have hcJ : c ∉ J := fun h => hp.centre_not_mem (hJ.1.1 h)
  have hcard : (insert c J).card = J.card + 1 := Finset.card_insert_of_notMem hcJ
  refine ⟨⟨?_, ?_⟩, hcard⟩
  · intro v
    by_cases hv : v ∈ X
    · rcases hJ.1.2 v hv with h | ⟨y, hy, hadj⟩
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inr ⟨y, Finset.mem_insert_of_mem hy, hadj⟩
    · rcases hp.star v hv with h | hadj
      · exact Or.inl (h ▸ Finset.mem_insert_self c J)
      · exact Or.inr ⟨c, Finset.mem_insert_self c J, hadj⟩
  · intro S hS
    obtain ⟨hXD, hne⟩ := padded_restrict G X c S hp hS
    have h1 := hJ.2 _ hXD
    have h2 : 0 < (S \ X).card := Finset.card_pos.2 hne
    have h3 := Finset.card_sdiff_add_card_inter S X
    omega

/-- A dominating set of a padded graph with at most `ρ (γ_X + 1)` vertices gives a subset of `X`
that dominates `X` with at most `(2ρ - 1) γ_X` vertices. -/
theorem padded_ratio_transfer {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (S J : Finset V) (ρ : ℝ)
    (hp : IsPadded G X c) (hS : IsDominating G S) (hJ : IsMinXDominating G X J)
    (hX : X.Nonempty) (hρ : 1 ≤ ρ) (hle : (S.card : ℝ) ≤ ρ * ((J.card : ℝ) + 1)) :
    IsXDominating G X (S ∩ X) ∧ ((S ∩ X).card : ℝ) ≤ (2 * ρ - 1) * (J.card : ℝ) := by
  obtain ⟨hXD, hne⟩ := padded_restrict G X c S hp hS
  have hJne : 1 ≤ J.card := by
    obtain ⟨x, hx⟩ := hX
    rcases hJ.1.2 x hx with h | ⟨y, hy, _⟩
    · exact Finset.card_pos.2 ⟨x, h⟩
    · exact Finset.card_pos.2 ⟨y, hy⟩
  have h2 : 0 < (S \ X).card := Finset.card_pos.2 hne
  have h3 : (S \ X).card + (S ∩ X).card = S.card := Finset.card_sdiff_add_card_inter S X
  refine ⟨hXD, ?_⟩
  have h4 : ((S ∩ X).card : ℝ) + 1 ≤ (S.card : ℝ) := by
    have : (S ∩ X).card + 1 ≤ S.card := by omega
    exact_mod_cast this
  have hJ1 : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJne
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) (sub_nonneg.2 hJ1)]

/-- The number of vertices `n' = max(⌈m^{1/δ}⌉, m + 2)` of the padded graph. -/
noncomputable def padSize (δ : ℝ) (m : ℕ) : ℕ :=
  max (⌈(m : ℝ) ^ (1 / δ)⌉₊) (m + 2)

/-- `m ≤ n'^δ` and `n' ≤ 2 m^{1/δ}`. -/
theorem hardness_size_bounds (δ : ℝ) (m : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 2 ≤ m) :
    (m : ℝ) ≤ (padSize δ m : ℝ) ^ δ ∧ (padSize δ m : ℝ) ≤ 2 * (m : ℝ) ^ (1 / δ) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hx0 : (0 : ℝ) ≤ (m : ℝ) ^ (1 / δ) := Real.rpow_nonneg hm0 _
  have hx1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / δ) := Real.one_le_rpow hm1 (by positivity)
  constructor
  · have hN : (m : ℝ) ^ (1 / δ) ≤ (padSize δ m : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.2 (le_max_left _ _))
    have h1 := Real.rpow_le_rpow hx0 hN hδ.le
    have h2 : ((m : ℝ) ^ (1 / δ)) ^ δ = m := by
      rw [← Real.rpow_mul hm0]
      have : 1 / δ * δ = 1 := by field_simp
      rw [this, Real.rpow_one]
    rwa [h2] at h1
  · have hmx : (m : ℝ) ≤ (m : ℝ) ^ (1 / δ) := by
      have h1 : (1 : ℝ) ≤ 1 / δ := one_le_one_div hδ hδ1
      calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (m : ℝ) ^ (1 / δ) := Real.rpow_le_rpow_of_exponent_le hm1 h1
    have hc : ((⌈(m : ℝ) ^ (1 / δ)⌉₊ : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (1 / δ) := by
      have := Nat.ceil_lt_add_one hx0
      linarith
    have hm2 : (((m + 2 : ℕ)) : ℝ) ≤ 2 * (m : ℝ) ^ (1 / δ) := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      push_cast
      linarith
    unfold padSize
    rw [Nat.cast_max]
    exact max_le hc hm2

/-- `δ ln(n'/2) ≤ ln m`. -/
theorem hardness_log_bound (δ : ℝ) (m : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 2 ≤ m) :
    δ * Real.log ((padSize δ m : ℝ) / 2) ≤ Real.log (m : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨_, hb⟩ := hardness_size_bounds δ m hδ hδ1 hm
  have hpos : (0 : ℝ) < (padSize δ m : ℝ) / 2 := by
    have : 0 < padSize δ m := lt_of_lt_of_le (by omega : 0 < m + 2) (le_max_right _ _)
    positivity
  have hle : (padSize δ m : ℝ) / 2 ≤ (m : ℝ) ^ (1 / δ) := by linarith
  have h1 := Real.log_le_log hpos hle
  rw [Real.log_rpow hm0] at h1
  calc δ * Real.log ((padSize δ m : ℝ) / 2) ≤ δ * (1 / δ * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hδ.le
    _ = Real.log (m : ℝ) := by field_simp

/-- If `2ρ - 1 ≤ (1 - ε) δ ln(n'/2)` then `2ρ - 1 ≤ (1 - ε) ln m`. -/
theorem hardness_ratio_chain (δ ε ρ : ℝ) (m : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : ε ≤ 1)
    (hm : 2 ≤ m)
    (h : 2 * ρ - 1 ≤ (1 - ε) * δ * Real.log ((padSize δ m : ℝ) / 2)) :
    2 * ρ - 1 ≤ (1 - ε) * Real.log (m : ℝ) := by
  have h1 := hardness_log_bound δ m hδ hδ1 hm
  have h2 : 0 ≤ 1 - ε := by linarith
  calc 2 * ρ - 1 ≤ (1 - ε) * δ * Real.log ((padSize δ m : ℝ) / 2) := h
    _ = (1 - ε) * (δ * Real.log ((padSize δ m : ℝ) / 2)) := by ring
    _ ≤ (1 - ε) * Real.log (m : ℝ) := mul_le_mul_of_nonneg_left h1 h2

end Vega

/-!
# The guided family of choices

The family `K` of `c0` is built from the dominating sets `C_1, …, C_s` of the other strategies
(`seeds`): the modulator `X`, the empty set, the sets `C_j ∩ X`, the vertices of `X` that lie in at
least one of the sets (`seedUnion`) and the vertices of `X` that lie in at least half of them
(`seedMajority`). It has at most `s + 4` members (`guidedFamily_card_le`), so `c0` computes at most
`s + 4` sets `S_I`, each in `O(n + m)` time (`guidedFamily_cost`). Every dominating set `C_j` of the
seeds gives the bound `|T| ≤ |C_j| + |X \ (C_j ∩ X)|` (`c0_guidedFamily_le`), and `X ∈ K` gives
`|T| ≤ |C| + |X|` for every dominating set `C` (`c0_guidedFamily_additive`).
-/

namespace Vega

open Finset


/-- The vertices of `X` that lie in at least one of the seeds. -/
def seedUnion {V : Type*} [DecidableEq V] (X : Finset V) (seeds : List (Finset V)) : Finset V :=
  (seeds.foldr (fun C acc => C ∪ acc) ∅) ∩ X

/-- The vertices of `X` that lie in at least half of the seeds. -/
def seedMajority {V : Type*} [DecidableEq V] (X : Finset V) (seeds : List (Finset V)) :
    Finset V :=
  X.filter (fun x => seeds.length ≤ 2 * seeds.countP (fun C => decide (x ∈ C)))

/-- The sets `C ∩ X` for the seeds `C`. -/
def seedChoices {V : Type*} [DecidableEq V] (X : Finset V) (seeds : List (Finset V)) :
    Finset (Finset V) :=
  seeds.toFinset.image (fun C => C ∩ X)

/-- The family of choices of `c0` with the seeds `seeds`. -/
def guidedFamily {V : Type*} [DecidableEq V] (X : Finset V) (seeds : List (Finset V)) :
    Finset (Finset V) :=
  insert X (insert ∅ (insert (seedUnion X seeds) (insert (seedMajority X seeds)
    (seedChoices X seeds))))

/-- The family has at most `s + 4` choices for `s` seeds. -/
theorem guidedFamily_card_le {V : Type*} [DecidableEq V]
    (X : Finset V) (seeds : List (Finset V)) :
    (guidedFamily X seeds).card ≤ seeds.length + 4 := by
  have h5 : (seedChoices X seeds).card ≤ seeds.length := by
    unfold seedChoices
    exact (Finset.card_image_le).trans (List.toFinset_card_le seeds)
  have h4 := Finset.card_insert_le (seedMajority X seeds) (seedChoices X seeds)
  have h3 := Finset.card_insert_le (seedUnion X seeds)
    (insert (seedMajority X seeds) (seedChoices X seeds))
  have h2 := Finset.card_insert_le (∅ : Finset V)
    (insert (seedUnion X seeds) (insert (seedMajority X seeds) (seedChoices X seeds)))
  have h1 := Finset.card_insert_le X
    (insert ∅ (insert (seedUnion X seeds) (insert (seedMajority X seeds) (seedChoices X seeds))))
  unfold guidedFamily
  omega

/-- The number of vertex and edge visits of the `|K|` computations of `c0`, each of `n + m`
steps, is at most `(s + 4)(n + m)`. -/
theorem guidedFamily_cost {V : Type*} [DecidableEq V]
    (X : Finset V) (seeds : List (Finset V)) (n m : ℕ) :
    (guidedFamily X seeds).card * (n + m) ≤ (seeds.length + 4) * (n + m) :=
  Nat.mul_le_mul_right (n + m) (guidedFamily_card_le X seeds)

/-- The modulator is in the family. -/
theorem X_mem_guidedFamily {V : Type*} [DecidableEq V]
    (X : Finset V) (seeds : List (Finset V)) : X ∈ guidedFamily X seeds := by
  unfold guidedFamily
  exact Finset.mem_insert_self _ _

/-- The empty set is in the family. -/
theorem empty_mem_guidedFamily {V : Type*} [DecidableEq V]
    (X : Finset V) (seeds : List (Finset V)) : (∅ : Finset V) ∈ guidedFamily X seeds := by
  unfold guidedFamily
  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- For every seed `C`, the set `C ∩ X` is in the family. -/
theorem inter_mem_guidedFamily {V : Type*} [DecidableEq V]
    (X : Finset V) (seeds : List (Finset V)) (C : Finset V) (hC : C ∈ seeds) :
    C ∩ X ∈ guidedFamily X seeds := by
  unfold guidedFamily
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem ?_)))
  unfold seedChoices
  exact Finset.mem_image.2 ⟨C, List.mem_toFinset.2 hC, rfl⟩

/-- With the family of the seeds, the output of `c0` has at most `|C| + |X|` vertices for every
dominating set `C`. -/
theorem c0_guidedFamily_additive {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hC : IsDominating G C) : T.card ≤ C.card + X.card :=
  c0_additive G X _ I D P T C h (Finset.mem_coe.2 (X_mem_guidedFamily X seeds)) hC

/-- With the family of the seeds, the output of `c0` has at most `|C| + |X \ (C ∩ X)|` vertices
for every seed `C` that is a dominating set. -/
theorem c0_guidedFamily_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hC : IsDominating G C) :
    T.card ≤ C.card + (X \ (C ∩ X)).card :=
  c0_guided G X _ I D P T C h (Finset.mem_coe.2 (inter_mem_guidedFamily X seeds C hCs)) hC

/-- The same bound for a dominating set no larger than the output of `c0`, such as the output of
Furones. -/
theorem furones_guidedFamily_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (seeds : List (Finset V)) (I D P T S C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hS : IsDominating G S) (hle : S.card ≤ T.card)
    (hC : IsDominating G C) :
    IsDominating G S ∧ S.card ≤ C.card + (X \ (C ∩ X)).card :=
  furones_guided G X _ I D P T S C h (Finset.mem_coe.2 (inter_mem_guidedFamily X seeds C hCs))
    hS hle hC

end Vega

/-!
# The concrete strategy `c0` with the guided family: quality and cost together

This module states in one theorem what the strategy `c0` guarantees when its family of choices is
`guidedFamily X seeds`, from the dominating sets `seeds` of the other strategies, on a graph with
`n` vertices, `m` edges and a feedback vertex set `X`:

* the family has at most `s + 4` choices, `s` the number of seeds (`guidedFamily_card_le`);
* for every choice `I` and every set `D`, computing `near`, the pending set `P_I` and the set
  `S_I = I ∪ D ∪ P_I` from the adjacency lists takes at most `4m + 2n` steps (`buildCost_le`);
* the dynamic program on a rooted forest of `G - X` makes at most `2n + 1` calls (`dp_calls`) and
  returns the size of a minimum solution of the forest part at `I` (`dp_minimum_forest`);
* hence the `s + 4` choices take at most `(s + 4) ((4m + 2n) + (2n + 1))` steps in all;
* every output of `c0` is a dominating set of at most `|C| + |X|` vertices for every dominating
  set `C`, and of at most `|C| + |X \ (C ∩ X)|` vertices for every seed `C`
  (`c0_guidedFamily_additive`, `c0_guidedFamily_le`).

The bounds of the quality are those of `Vega.Guided`; the bounds of the cost are those of
`Vega.Costs` and `Vega.TreeDP`; the theorem puts them side by side for the same strategy.
-/

namespace Vega

/-- Quality and cost of `c0` with the guided family, for a graph with a feedback vertex set `X`. -/
theorem c0_strategy_guarantee {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V))
    (hX : ForestOutside G X) :
    (guidedFamily X seeds).card ≤ seeds.length + 4 ∧
    (∀ I D : Finset V, buildCost G X I D ≤ 4 * G.edgeFinset.card + 2 * Fintype.card V) ∧
    (∀ F : RF V, IsRooted G X F → F.calls ≤ 2 * Fintype.card V + 1) ∧
    (∀ I : Finset V, ∃ F : RF V, ∃ k : ℕ,
      (agg (fun v => decide (∃ x ∈ I, G.Adj x v)) F).2.2.1 = some k ∧
        (∃ D, IsMinForestPart G X I D ∧ D.card = k) ∧
        ∀ D', ForestPart G X I D' → k ≤ D'.card) ∧
    (guidedFamily X seeds).card *
        ((4 * G.edgeFinset.card + 2 * Fintype.card V) + (2 * Fintype.card V + 1)) ≤
      (seeds.length + 4) *
        ((4 * G.edgeFinset.card + 2 * Fintype.card V) + (2 * Fintype.card V + 1)) ∧
    (∀ I D P T : Finset V,
      IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T →
        IsDominating G T ∧ (∀ C : Finset V, IsDominating G C → T.card ≤ C.card + X.card) ∧
          ∀ C ∈ seeds, IsDominating G C → T.card ≤ C.card + (X \ (C ∩ X)).card) := by
  refine ⟨guidedFamily_card_le X seeds, fun I D => buildCost_le G X I D, ?_, ?_, ?_, ?_⟩
  · intro F hF
    have h1 := dp_calls G X F hF
    have h2 : F.verts.card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  · intro I
    exact dp_minimum_forest G X I hX (fun v => decide (∃ x ∈ I, G.Adj x v))
      (fun v => decide_eq_true_iff)
  · exact Nat.mul_le_mul_right _ (guidedFamily_card_le X seeds)
  · intro I D P T h
    exact ⟨c0_isDominating G X _ I D P T h,
      fun C hC => c0_guidedFamily_additive G X seeds I D P T C h hC,
      fun C hCs hC => c0_guidedFamily_le G X seeds I D P T C h hCs hC⟩

end Vega

/-!
# An instance-sensitive bound for `c0`

The bound `|T| ≤ |C| + |X \ (C ∩ X)|` charges to the strategy every vertex of `X` outside the
dominating set `C`. Only the vertices of `X` that are *exposed* to `C ∩ X` can be pending at
`I = C ∩ X`: those in `X \ C` with no neighbour in `C ∩ X` (`exposed`). This gives

* `choice_card_le_exposed`, `c0_exposed`: `|T| ≤ |C| + |exposed G X (C ∩ X)|`, never larger than
  the bound of `Vega.C0` (`exposed_card_le`);
* `c0_guidedFamily_exposed`: the same for every seed `C` of the guided family;
* `c0_guidedFamily_exact`, `furones_guidedFamily_exact`: when some seed `C` is a minimum
  dominating set and every vertex of `X` is in `C` or adjacent to a vertex of `C ∩ X`, the output
  has exactly `γ(G)` vertices, whatever the size of `X`.
-/

namespace Vega

open Finset

/-- The vertices of `X` outside `J` that have no neighbour in `J`. -/
def exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X J : Finset V) : Finset V :=
  X.filter (fun x => x ∉ J ∧ ∀ y ∈ J, ¬ G.Adj y x)

/-- The exposed vertices are among the vertices of `X \ J`. -/
theorem exposed_card_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X J : Finset V) : (exposed G X J).card ≤ (X \ J).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hxX, hxJ, -⟩ := mem_filter.1 hx
  exact mem_sdiff.2 ⟨hxX, hxJ⟩

/-- No vertex is exposed when every vertex of `X` is in `J` or adjacent to a vertex of `J`. -/
theorem exposed_eq_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X J : Finset V) (h : ∀ x ∈ X, x ∈ J ∨ ∃ y ∈ J, G.Adj y x) : exposed G X J = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hxX, hxJ, hno⟩ := mem_filter.1 hx
  rcases h x hxX with h1 | ⟨y, hy, hyx⟩
  · exact hxJ h1
  · exact hno y hy hyx

/-- The pending set at `I` consists of exposed vertices. -/
theorem pending_subset_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X I D P : Finset V) (hP : IsPending G X I D P) :
    P ⊆ exposed G X I := by
  intro x hx
  obtain ⟨hxX, hxI, hno, -⟩ := (hP x).1 hx
  exact mem_filter.2 ⟨hxX, hxI, hno⟩

/-- At `I = C ∩ X` the set of the choice has at most `|C| + |exposed G X I|` vertices. -/
theorem choice_card_le_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X C I D P T : Finset V) (hC : IsDominating G C)
    (hI : I = C ∩ X) (h : IsChoiceOutput G X I D P T) :
    T.card ≤ C.card + (exposed G X I).card := by
  obtain ⟨-, hD, hP, rfl⟩ := h
  subst hI
  have h1 : D.card ≤ (C \ X).card := hD.2 _ (forestPart_of_dominating G X C hC)
  have h2 : (C ∩ X).card + (C \ X).card = C.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_inter C X
  have h3 : P.card ≤ (exposed G X (C ∩ X)).card :=
    card_le_card (pending_subset_exposed G X (C ∩ X) D P hP)
  have h4 := card_union_le ((C ∩ X) ∪ D) P
  have h5 := card_union_le (C ∩ X) D
  omega

/-- When `C ∩ X ∈ K`, the output of `c0` has at most `|C| + |exposed G X (C ∩ X)|` vertices. -/
theorem c0_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (K : Set (Finset V)) (I D P T C : Finset V) (h : IsC0Output G X K I D P T)
    (hI : C ∩ X ∈ K) (hC : IsDominating G C) :
    T.card ≤ C.card + (exposed G X (C ∩ X)).card := by
  obtain ⟨D', P', T', hout⟩ := exists_choiceOutput G X (C ∩ X) (C \ X) inter_subset_right
    (forestPart_of_dominating G X C hC)
  have h1 := h.2.2 (C ∩ X) D' P' T' hI hout
  have h2 := choice_card_le_exposed G X C (C ∩ X) D' P' T' hC rfl hout
  omega

/-- With the family of the seeds, the output of `c0` has at most `|C| + |exposed G X (C ∩ X)|`
vertices for every seed `C` that is a dominating set. -/
theorem c0_guidedFamily_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hC : IsDominating G C) :
    T.card ≤ C.card + (exposed G X (C ∩ X)).card :=
  c0_exposed G X _ I D P T C h (Finset.mem_coe.2 (inter_mem_guidedFamily X seeds C hCs)) hC

/-- When a seed `C` is a minimum dominating set and every vertex of `X` is in `C` or adjacent to a
vertex of `C ∩ X`, the output of `c0` is a minimum dominating set, for every size of `X`. -/
theorem c0_guidedFamily_exact {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hC : IsMinimumDominating G C)
    (hX : ∀ x ∈ X, x ∈ C ∩ X ∨ ∃ y ∈ C ∩ X, G.Adj y x) : T.card = C.card := by
  have h1 := c0_guidedFamily_exposed G X seeds I D P T C h hCs hC.1
  rw [exposed_eq_empty G X (C ∩ X) hX, Finset.card_empty] at h1
  have h2 : C.card ≤ T.card := hC.2 T (c0_isDominating G X _ I D P T h)
  omega

/-- The same for a dominating set no larger than the output of `c0`, such as the output of
Furones. -/
theorem furones_guidedFamily_exact {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (I D P T S C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hC : IsMinimumDominating G C)
    (hX : ∀ x ∈ X, x ∈ C ∩ X ∨ ∃ y ∈ C ∩ X, G.Adj y x)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) : IsDominating G S ∧ S.card = C.card := by
  have h1 := c0_guidedFamily_exact G X seeds I D P T C h hCs hC hX
  have h2 : C.card ≤ S.card := hC.2 S hS
  exact ⟨hS, by omega⟩

end Vega

/-!
# The steps of the implementation

`pyChoiceSteps G X I D` is the number of elementary steps that `_solve_choice` of
`furones/almost_tree.py` counts for the choice `I`, with `D` the set of the vertices of the forest
chosen by its dynamic program: a step is a vertex visited or an adjacency entry read. The terms
follow the passes of the function in order:

* `I.card + scanCost G I`: `near` is set on `I` and on its neighbours;
* `X.card + scanCost G (non-near vertices of X)`: the loop that computes `gain`;
* `n - |X|` three times: the dynamic program, the choice of the states and the reconstruction,
  each over the vertices of the forest;
* `I.card + scanCost G I` and `scanCost G D`: the reconstruction marks the neighbours of `I` and
  of the chosen vertices of the forest;
* `X.card`: the last loop over the modulator.

The Python function adds the same quantities to `info['steps']`, and `car/car_steps.py` checks
that the counts do not exceed the bounds proved here (`pyChoiceSteps_le`, `pyChoiceSteps_total`).
-/

namespace Vega

open Finset

/-- The steps counted by `_solve_choice` for the choice `I`. -/
def pyChoiceSteps {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X I D : Finset V) : ℕ :=
  (I.card + scanCost G I) +
    (X.card + scanCost G (X.filter (fun x => x ∉ I ∧ x ∉ markNear G I))) +
    (Fintype.card V - X.card) + (Fintype.card V - X.card) +
    (I.card + scanCost G I) + (Fintype.card V - X.card) + scanCost G D + X.card

/-- One choice takes at most `4n + 8m` steps. -/
theorem pyChoiceSteps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X I D : Finset V) (hI : I ⊆ X) :
    pyChoiceSteps G X I D ≤ 4 * Fintype.card V + 8 * G.edgeFinset.card := by
  have h1 := scanCost_le G I
  have h2 := scanCost_le G (X.filter (fun x => x ∉ I ∧ x ∉ markNear G I))
  have h3 := scanCost_le G D
  have h4 : I.card ≤ X.card := card_le_card hI
  have h5 : X.card ≤ Fintype.card V := card_le_univ X
  unfold pyChoiceSteps
  omega

/-- Every choice of the guided family is a subset of the modulator. -/
theorem guidedFamily_subset {V : Type*} [DecidableEq V] (X : Finset V) (seeds : List (Finset V))
    (I : Finset V) (hI : I ∈ guidedFamily X seeds) : I ⊆ X := by
  unfold guidedFamily at hI
  simp only [mem_insert] at hI
  rcases hI with rfl | rfl | rfl | rfl | hI
  · exact Subset.refl _
  · exact empty_subset _
  · exact inter_subset_right
  · exact filter_subset _ _
  · unfold seedChoices at hI
    obtain ⟨C, -, rfl⟩ := mem_image.1 hI
    exact inter_subset_right

/-- The `|K| ≤ s + 4` choices of the guided family take at most `(s + 4)(4n + 8m)` steps in all,
whatever the sets `D I` chosen by the dynamic program. -/
theorem pyChoiceSteps_total {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (D : Finset V → Finset V) :
    ∑ I ∈ guidedFamily X seeds, pyChoiceSteps G X I (D I) ≤
      (seeds.length + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card) := by
  calc ∑ I ∈ guidedFamily X seeds, pyChoiceSteps G X I (D I)
      ≤ (guidedFamily X seeds).card • (4 * Fintype.card V + 8 * G.edgeFinset.card) :=
        sum_le_card_nsmul _ _ _
          (fun I hI => pyChoiceSteps_le G X I (D I) (guidedFamily_subset X seeds I hI))
    _ = (guidedFamily X seeds).card * (4 * Fintype.card V + 8 * G.edgeFinset.card) :=
        smul_eq_mul _ _
    _ ≤ (seeds.length + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card) :=
        Nat.mul_le_mul_right _ (guidedFamily_card_le X seeds)

end Vega

/-!
# The portfolio: quality and steps of the output of Furones

Furones runs a list `cs` of strategies and returns the smallest of the dominating sets they
produce (`IsPortfolioOutput`). Two things follow for every strategy at once, and are proved here
without looking inside the other strategies:

* the output is a dominating set, no larger than the set of each strategy; so every guarantee of
  one strategy holds for the output, in particular the bounds of `c0`
  (`portfolio_exposed`, `portfolio_exact`);
* the steps of the whole run are the sum of the steps of the strategies, and are linear in
  `n + m` as soon as each strategy has a linear bound (`portfolio_steps_linear`), with the bound
  `(s + 4)(4n + 8m)` proved in `Vega.PySteps` for `c0`.

The linear bounds of the other strategies are hypotheses of `portfolio_steps_linear`: they are
measured on the implementation, which counts the reads of the graph made by each strategy
(`furones/steps.py`, `car/car_portfolio_steps.py`), and are not proved here. `Vega.StrategySteps`
proves them from the operations that a strategy makes (`portfolio_steps_proved`).
-/

namespace Vega

open Finset

/-- `S` is the smallest of the dominating sets of the list `cs`. -/
def IsPortfolioOutput {V : Type*} [DecidableEq V] (G : SimpleGraph V) (cs : List (Finset V))
    (S : Finset V) : Prop :=
  S ∈ cs ∧ (∀ C ∈ cs, IsDominating G C) ∧ ∀ C ∈ cs, S.card ≤ C.card

/-- The output of the portfolio is a dominating set. -/
theorem portfolio_dominating {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (cs : List (Finset V)) (S : Finset V) (h : IsPortfolioOutput G cs S) : IsDominating G S :=
  h.2.1 S h.1

/-- The output is no larger than the set of any strategy of the portfolio. -/
theorem portfolio_le_each {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (cs : List (Finset V)) (S C : Finset V) (h : IsPortfolioOutput G cs S) (hC : C ∈ cs) :
    S.card ≤ C.card :=
  h.2.2 C hC

/-- If `c0` with the guided family is in the portfolio, the output has at most
`|C| + |exposed G X (C ∩ X)|` vertices for every seed `C`. -/
theorem portfolio_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (seeds : List (Finset V)) (I D P T C S : Finset V) (cs : List (Finset V))
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hT : T ∈ cs) (hS : IsPortfolioOutput G cs S) (hCs : C ∈ seeds) (hC : IsDominating G C) :
    IsDominating G S ∧ S.card ≤ C.card + (exposed G X (C ∩ X)).card :=
  ⟨portfolio_dominating G cs S hS,
    (portfolio_le_each G cs S T hS hT).trans
      (c0_guidedFamily_exposed G X seeds I D P T C h hCs hC)⟩

/-- If `c0` with the guided family is in the portfolio, a seed `C` is a minimum dominating set and
no vertex of `X` is exposed to `C ∩ X`, the output is a minimum dominating set. -/
theorem portfolio_exact {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (seeds : List (Finset V)) (I D P T C S : Finset V) (cs : List (Finset V))
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hT : T ∈ cs) (hS : IsPortfolioOutput G cs S) (hCs : C ∈ seeds)
    (hC : IsMinimumDominating G C) (hX : ∀ x ∈ X, x ∈ C ∩ X ∨ ∃ y ∈ C ∩ X, G.Adj y x) :
    S.card = C.card := by
  have h1 := portfolio_le_each G cs S T hS hT
  have h2 := c0_guidedFamily_exact G X seeds I D P T C h hCs hC hX
  have h3 : C.card ≤ S.card := hC.2 S (portfolio_dominating G cs S hS)
  omega

/-- The steps of the portfolio are linear in `n + m`: if `c0` takes at most `(s + 4)(4n + 8m)`
steps and each other strategy `i` of the finite set `S` takes at most `c i * (n + m)`, the total is
at most `(8 (s + 4) + ∑ c i) (n + m)`. -/
theorem portfolio_steps_linear {ι : Type*} (S : Finset ι) (steps c : ι → ℕ)
    (n m s c0 : ℕ) (h0 : c0 ≤ (s + 4) * (4 * n + 8 * m))
    (h : ∀ i ∈ S, steps i ≤ c i * (n + m)) :
    c0 + ∑ i ∈ S, steps i ≤ (8 * (s + 4) + ∑ i ∈ S, c i) * (n + m) := by
  have h1 : ∑ i ∈ S, steps i ≤ ∑ i ∈ S, c i * (n + m) := sum_le_sum h
  have h2 : ∑ i ∈ S, c i * (n + m) = (∑ i ∈ S, c i) * (n + m) := (sum_mul S c (n + m)).symm
  have h3 : c0 ≤ 8 * (s + 4) * (n + m) := by
    refine h0.trans ?_
    calc (s + 4) * (4 * n + 8 * m) ≤ (s + 4) * (8 * (n + m)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 8 * (s + 4) * (n + m) := by ring
  have h4 := add_le_add h3 (h1.trans h2.le)
  rw [← add_mul] at h4
  exact h4

end Vega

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

/-!
# The quotient by true twins (Lemma `lem:twins`)

Two vertices are true twins when they have the same closed neighbourhood. A set `R` of
representatives has one vertex of each class of true twins (`IsTwinReps`), and the quotient
`Q` is the subgraph of `G` induced by `R` (`twinQuotient`), as in the proof of the lemma. The file
proves

* `twin_lift`: a dominating set of `Q` is a dominating set of `G` with the same number of
  vertices;
* `twin_down`: a dominating set of `G` gives a dominating set of `Q` with at most as many
  vertices;
* `twin_gamma`: a minimum dominating set of `Q` is a minimum dominating set of `G`, with the same
  number of vertices;
* `twin_forest`: a feedback vertex set `X` of `G` gives a feedback vertex set of `Q` with at most
  `|X|` vertices.
-/

namespace Vega

/-- The closed neighbourhood of `v`. -/
def closedNbr {V : Type*} (G : SimpleGraph V) (v : V) : Set V :=
  {u | u = v ∨ G.Adj v u}

/-- `R` has exactly one vertex of each class of true twins. -/
structure IsTwinReps {V : Type*} (G : SimpleGraph V) (R : Finset V) : Prop where
  /-- Every vertex has a true twin in `R`. -/
  cover : ∀ v, ∃ r ∈ R, closedNbr G v = closedNbr G r
  /-- Two true twins in `R` are equal. -/
  inj : ∀ r ∈ R, ∀ s ∈ R, closedNbr G r = closedNbr G s → r = s

/-- The quotient by true twins: the subgraph induced by the representatives. -/
def twinQuotient {V : Type*} (G : SimpleGraph V) (R : Finset V) : SimpleGraph (R : Set V) :=
  G.induce (R : Set V)

/-- A vertex belongs to its closed neighbourhood. -/
theorem mem_closedNbr_self {V : Type*} (G : SimpleGraph V) (v : V) : v ∈ closedNbr G v :=
  Or.inl rfl

/-- A neighbour of `u` belongs to the closed neighbourhood of `u`. -/
theorem closedNbr_of_adj {V : Type*} (G : SimpleGraph V) (u v : V) (h : G.Adj u v) :
    v ∈ closedNbr G u :=
  Or.inr h

/-- A dominating set of the quotient, seen in `G`. -/
def liftSet {V : Type*} [DecidableEq V] (R : Finset V) (D : Finset (R : Set V)) : Finset V :=
  D.image Subtype.val

/-- `liftSet` does not change the number of vertices. -/
theorem liftSet_card {V : Type*} [DecidableEq V] (R : Finset V) (D : Finset (R : Set V)) :
    (liftSet R D).card = D.card :=
  Finset.card_image_of_injective _ Subtype.val_injective

/-- A dominating set of the quotient lifts to a dominating set of `G` with the same size. -/
theorem twin_lift {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (hR : IsTwinReps G R) (D : Finset (R : Set V))
    (hD : IsDominating (twinQuotient G R) D) :
    IsDominating G (liftSet R D) ∧ (liftSet R D).card = D.card := by
  refine ⟨?_, liftSet_card R D⟩
  intro v
  obtain ⟨r, hr, hvr⟩ := hR.cover v
  have hrmem : v ∈ closedNbr G r := by
    rw [← hvr]
    exact mem_closedNbr_self G v
  have hrR : r ∈ (R : Set V) := Finset.mem_coe.2 hr
  rcases hD ⟨r, hrR⟩ with h | ⟨d, hd, hadj⟩
  · rcases hrmem with h1 | h1
    · left
      rw [h1]
      exact Finset.mem_image.2 ⟨⟨r, hrR⟩, h, rfl⟩
    · right
      exact ⟨r, Finset.mem_image.2 ⟨⟨r, hrR⟩, h, rfl⟩, h1⟩
  · have hadj' : G.Adj d.1 r := hadj
    have hd1 : d.1 ∈ liftSet R D := Finset.mem_image.2 ⟨d, hd, rfl⟩
    have hdv : d.1 ∈ closedNbr G v := by
      rw [hvr]
      exact Or.inr hadj'.symm
    rcases hdv with h1 | h1
    · left
      rw [← h1]
      exact hd1
    · right
      exact ⟨d.1, hd1, h1.symm⟩

/-- A dominating set of `G` gives a dominating set of the quotient with at most as many vertices. -/
theorem twin_down {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (hR : IsTwinReps G R) (C : Finset V)
    (hC : IsDominating G C) :
    ∃ D : Finset (R : Set V), IsDominating (twinQuotient G R) D ∧ D.card ≤ C.card := by
  choose rep hrepR hrepeq using hR.cover
  refine ⟨C.image (fun d => (⟨rep d, Finset.mem_coe.2 (hrepR d)⟩ : (R : Set V))), ?_,
    Finset.card_image_le⟩
  intro r
  have hrR : r.1 ∈ R := Finset.mem_coe.1 r.2
  rcases hC r.1 with h | ⟨d, hd, hadj⟩
  · left
    refine Finset.mem_image.2 ⟨r.1, h, ?_⟩
    apply Subtype.ext
    exact hR.inj _ (hrepR r.1) _ hrR (hrepeq r.1).symm
  · have hrmem : r.1 ∈ closedNbr G d := Or.inr hadj
    rw [hrepeq d] at hrmem
    have hdmem : (⟨rep d, Finset.mem_coe.2 (hrepR d)⟩ : (R : Set V)) ∈
        C.image (fun d => (⟨rep d, Finset.mem_coe.2 (hrepR d)⟩ : (R : Set V))) :=
      Finset.mem_image.2 ⟨d, hd, rfl⟩
    rcases hrmem with h1 | h1
    · left
      have : (⟨rep d, Finset.mem_coe.2 (hrepR d)⟩ : (R : Set V)) = r := Subtype.ext h1.symm
      rw [← this]
      exact hdmem
    · right
      exact ⟨⟨rep d, Finset.mem_coe.2 (hrepR d)⟩, hdmem, h1⟩

/-- The minimum dominating sets of the quotient lift to minimum dominating sets of `G`. -/
theorem twin_gamma {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (hR : IsTwinReps G R) (D : Finset (R : Set V))
    (hD : ∀ D' : Finset (R : Set V), IsDominating (twinQuotient G R) D' → D.card ≤ D'.card)
    (hDd : IsDominating (twinQuotient G R) D) :
    IsMinimumDominating G (liftSet R D) ∧ (liftSet R D).card = D.card := by
  obtain ⟨h1, h2⟩ := twin_lift G R hR D hDd
  refine ⟨⟨h1, ?_⟩, h2⟩
  intro C hC
  obtain ⟨D', hD', hle⟩ := twin_down G R hR C hC
  rw [h2]
  exact le_trans (hD D' hD') hle

/-- A feedback vertex set of `G` gives a feedback vertex set of the quotient with at most as many
vertices. -/
theorem twin_forest {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (hR : IsTwinReps G R) (X : Finset V)
    (hX : ForestOutside G X) :
    ∃ X' : Finset (R : Set V), X'.card ≤ X.card ∧ ForestOutside (twinQuotient G R) X' := by
  choose rep hrepR hrepeq using hR.cover
  let X' : Finset (R : Set V) :=
    X.image (fun d => (⟨rep d, Finset.mem_coe.2 (hrepR d)⟩ : (R : Set V)))
  refine ⟨X', Finset.card_image_le, ?_⟩
  have hnot : ∀ r : (R : Set V), r ∉ X' → r.1 ∉ X := by
    intro r hr hrX
    apply hr
    refine Finset.mem_image.2 ⟨r.1, hrX, ?_⟩
    apply Subtype.ext
    exact hR.inj _ (hrepR r.1) _ (Finset.mem_coe.1 r.2) (hrepeq r.1).symm
  let f : (twinQuotient G R).induce {v | v ∉ X'} →g G.induce {v | v ∉ X} :=
    { toFun := fun v => ⟨v.1.1, hnot v.1 v.2⟩
      map_rel' := fun hr => hr }
  exact SimpleGraph.IsAcyclic.comap f
    (fun a b hab => Subtype.ext (Subtype.ext (Subtype.mk.inj hab))) hX

end Vega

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

/-!
# The padded graph on `Fin n` and the reduction of Proposition `prop:hard`

For a graph `H` on `Fin m` and `n ≥ m + 2`, `padGraph m n H` is the graph on `Fin n` whose
vertices below `m` induce `H`, whose vertex `m` (the centre) is adjacent to all the vertices above
`m`, and in which no other pair is adjacent. The file proves

* `padGraph_padded`: it is a padded graph (`IsPadded`) with modulator `padX m n` and centre
  `padCentre`, and `padded_forestOutside`: its modulator is a feedback vertex set;
* `pad_dominating`: a dominating set `C` of `H` gives a dominating set of the padded graph with at
  most `|C| + 1` vertices;
* `restrict_dominating`: a dominating set `S` of the padded graph gives a dominating set of `H`
  with at most `|S| - 1` vertices (`restrictSet`).
-/

namespace Vega

/-- A graph in which every edge has an endpoint of degree one is acyclic. -/
theorem acyclic_of_leaf_edges {W : Type*} (G : SimpleGraph W)
    (h : ∀ a b, G.Adj a b → (∀ x, G.Adj a x → x = b) ∨ (∀ x, G.Adj b x → x = a)) :
    G.IsAcyclic := by
  refine SimpleGraph.isAcyclic_iff_forall_isBridge.2 ?_
  intro e
  refine Sym2.ind (fun a b => ?_) e
  intro hab
  have hab' : G.Adj a b := hab
  rw [SimpleGraph.isBridge_iff]
  try refine ⟨hab', ?_⟩
  rcases h a b hab' with h1 | h1
  · refine not_reachable_of_isolated (G \ SimpleGraph.fromEdgeSet {s(a, b)}) a b ?_
      (G.ne_of_adj hab').symm
    intro x hx
    obtain ⟨hax, hnot⟩ := (SimpleGraph.sdiff_adj _ _ _ _).1 hx
    apply hnot
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, G.ne_of_adj hax⟩
    rw [h1 x hax]
    exact Set.mem_singleton _
  · intro hr
    refine not_reachable_of_isolated (G \ SimpleGraph.fromEdgeSet {s(a, b)}) b a ?_
      (G.ne_of_adj hab') hr.symm
    intro x hx
    obtain ⟨hbx, hnot⟩ := (SimpleGraph.sdiff_adj _ _ _ _).1 hx
    apply hnot
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, G.ne_of_adj hbx⟩
    rw [h1 x hbx]
    exact Set.mem_singleton_iff.2 Sym2.eq_swap

/-- The modulator of a padded graph is a feedback vertex set: the rest is a star. -/
theorem padded_forestOutside {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (hp : IsPadded G X c) :
    ForestOutside G X := by
  unfold ForestOutside
  apply acyclic_of_leaf_edges
  intro a b hab
  have hab' : G.Adj a.1 b.1 := hab
  by_cases ha : a.1 = c
  · right
    intro x hx
    have hx' : G.Adj b.1 x.1 := hx
    have hbc : b.1 ≠ c := by
      intro hbc
      rw [ha, hbc] at hab'
      exact absurd rfl (G.ne_of_adj hab')
    have hxc : x.1 = c := by
      by_contra hxc
      exact hp.leaves b.1 x.1 b.2 x.2 hbc hxc hx'
    apply Subtype.ext
    rw [hxc, ha]
  · left
    intro x hx
    have hx' : G.Adj a.1 x.1 := hx
    have hbc : b.1 = c := by
      by_contra hbc
      exact hp.leaves a.1 b.1 a.2 b.2 ha hbc hab'
    have hxc : x.1 = c := by
      by_contra hxc
      exact hp.leaves a.1 x.1 a.2 x.2 ha hxc hx'
    apply Subtype.ext
    rw [hxc, hbc]

/-- The relation behind `padGraph`. -/
def padRel (m n : ℕ) (H : SimpleGraph (Fin m)) (a b : Fin n) : Prop :=
  (∃ (ha : a.1 < m) (hb : b.1 < m), H.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨ (a.1 = m ∧ m < b.1)

/-- The padded graph on `Fin n`: `H` on the vertices below `m`, and the centre `m` joined to every
vertex above it. -/
def padGraph (m n : ℕ) (H : SimpleGraph (Fin m)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (padRel m n H)

/-- The vertices of `H` in the padded graph. -/
def padX (m n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v.1 < m)

/-- A vertex of `Fin n` is in the modulator `padX m n` exactly when its index is below `m`. -/
theorem mem_padX {m n : ℕ} (v : Fin n) : v ∈ padX m n ↔ v.1 < m := by
  simp [padX]

/-- The centre of the star. -/
def padCentre (m n : ℕ) (h : m < n) : Fin n := ⟨m, h⟩

/-- The inclusion of `Fin m` in `Fin n`. -/
def padIncl {m n : ℕ} (h : m ≤ n) (i : Fin m) : Fin n := ⟨i.1, lt_of_lt_of_le i.2 h⟩

/-- The inclusion `padIncl` of `Fin m` in `Fin n` is injective. -/
theorem padIncl_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (padIncl h) := by
  intro a b hab
  exact Fin.ext (Fin.mk.inj hab)

/-- Two vertices below `m` are adjacent in the padded graph exactly when they are adjacent in `H`. -/
theorem padGraph_adj_inner {m n : ℕ} (H : SimpleGraph (Fin m)) (a b : Fin n)
    (ha : a.1 < m) (hb : b.1 < m) :
    (padGraph m n H).Adj a b ↔ H.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  unfold padGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨_, _, hH⟩ | ⟨h1, _⟩
      · exact hH
      · omega
    · rcases h with ⟨_, _, hH⟩ | ⟨h1, _⟩
      · exact hH.symm
      · omega
  · intro hH
    refine ⟨?_, Or.inl (Or.inl ⟨ha, hb, hH⟩)⟩
    intro hab
    exact H.ne_of_adj hH (by subst hab; rfl)

/-- No edge of the padded graph joins a vertex below `m` to a vertex from `m` on: no edge leaves the modulator. -/
theorem padGraph_not_adj_mixed {m n : ℕ} (H : SimpleGraph (Fin m)) (a b : Fin n)
    (ha : a.1 < m) (hb : m ≤ b.1) : ¬ (padGraph m n H).Adj a b := by
  unfold padGraph
  rw [SimpleGraph.fromRel_adj]
  rintro ⟨_, h | h⟩
  · rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> omega
  · rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> omega

/-- Two vertices from `m` on are adjacent in the padded graph exactly when they are distinct and one of them is the centre `m`: they form a star. -/
theorem padGraph_adj_outer {m n : ℕ} (H : SimpleGraph (Fin m)) (a b : Fin n)
    (ha : m ≤ a.1) (hb : m ≤ b.1) :
    (padGraph m n H).Adj a b ↔ a ≠ b ∧ (a.1 = m ∨ b.1 = m) := by
  unfold padGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · rcases h with ⟨h1, _, _⟩ | ⟨h1, _⟩
      · omega
      · exact ⟨hne, Or.inl h1⟩
    · rcases h with ⟨h1, _, _⟩ | ⟨h1, _⟩
      · omega
      · exact ⟨hne, Or.inr h1⟩
  · rintro ⟨hne, h⟩
    have hv : a.1 ≠ b.1 := fun e => hne (Fin.ext e)
    rcases h with h | h
    · exact ⟨hne, Or.inl (Or.inr ⟨h, by omega⟩)⟩
    · exact ⟨hne, Or.inr (Or.inr ⟨h, by omega⟩)⟩

/-- The centre of the padded graph is adjacent to every vertex above it. -/
theorem padGraph_adj_centre {m n : ℕ} (H : SimpleGraph (Fin m)) (h : m < n) (b : Fin n)
    (hb : m < b.1) : (padGraph m n H).Adj (padCentre m n h) b := by
  refine (padGraph_adj_outer H (padCentre m n h) b (le_refl m) (le_of_lt hb)).2 ⟨?_, Or.inl rfl⟩
  intro e
  have e' := congrArg Fin.val e
  have h0 : (padCentre m n h).1 = m := rfl
  omega

/-- The padded graph is a padded graph in the sense of `IsPadded`. -/
theorem padGraph_padded {m n : ℕ} (H : SimpleGraph (Fin m)) (h : m < n) :
    IsPadded (padGraph m n H) (padX m n) (padCentre m n h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc
    rw [mem_padX] at hc
    have h0 : (padCentre m n h).1 = m := rfl
    omega
  · intro v hv
    rw [mem_padX] at hv
    have hm : m ≤ v.1 := not_lt.1 hv
    rcases Nat.eq_or_lt_of_le hm with h1 | h1
    · left
      exact Fin.ext h1.symm
    · right
      exact padGraph_adj_centre H h v h1
  · intro x hx v hv
    rw [mem_padX] at hx hv
    exact padGraph_not_adj_mixed H x v hx (not_lt.1 hv)
  · intro u v hu hv huc hvc
    rw [mem_padX] at hu hv
    rw [padGraph_adj_outer H u v (not_lt.1 hu) (not_lt.1 hv)]
    rintro ⟨_, h1 | h1⟩
    · exact huc (Fin.ext h1)
    · exact hvc (Fin.ext h1)

/-- The modulator `padX m n` has exactly `m` vertices when `m ≤ n`. -/
theorem card_padX {m n : ℕ} (h : m ≤ n) : (padX m n).card = m := by
  have : padX m n = (Finset.univ : Finset (Fin m)).image (padIncl h) := by
    ext v
    rw [mem_padX, Finset.mem_image]
    constructor
    · intro hv
      exact ⟨⟨v.1, hv⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · rintro ⟨i, _, rfl⟩
      exact i.2
  rw [this, Finset.card_image_of_injective _ (padIncl_injective h)]
  simp

/-- A dominating set of `H` gives a dominating set of the padded graph with one more vertex. -/
theorem pad_dominating {m n : ℕ} (H : SimpleGraph (Fin m)) (hmn : m + 2 ≤ n)
    (C : Finset (Fin m)) (hC : IsDominating H C) :
    IsDominating (padGraph m n H)
      (insert (padCentre m n (by omega)) (C.image (padIncl (by omega : m ≤ n)))) ∧
    (insert (padCentre m n (by omega)) (C.image (padIncl (by omega : m ≤ n)))).card ≤
      C.card + 1 := by
  refine ⟨?_, ?_⟩
  · intro v
    by_cases hv : v.1 < m
    · rcases hC ⟨v.1, hv⟩ with h | ⟨u, hu, hadj⟩
      · left
        exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨v.1, hv⟩, h, Fin.ext rfl⟩)
      · right
        refine ⟨padIncl (by omega : m ≤ n) u, Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨u, hu, rfl⟩), ?_⟩
        exact (padGraph_adj_inner H (padIncl (by omega : m ≤ n) u) v u.2 hv).2 hadj
    · have hm : m ≤ v.1 := not_lt.1 hv
      rcases Nat.eq_or_lt_of_le hm with h1 | h1
      · left
        exact Finset.mem_insert.2 (Or.inl (Fin.ext h1.symm))
      · right
        exact ⟨padCentre m n (by omega), Finset.mem_insert_self _ _,
          padGraph_adj_centre H (by omega) v h1⟩
  · exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_image_le 1)

/-- The vertices of `H` that belong to a set of the padded graph. -/
def restrictSet {m n : ℕ} (h : m ≤ n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => padIncl h i ∈ S)

/-- A dominating set of the padded graph gives a dominating set of `H` with at least one vertex
fewer. -/
theorem restrict_dominating {m n : ℕ} (H : SimpleGraph (Fin m)) (hmn : m + 2 ≤ n)
    (S : Finset (Fin n)) (hS : IsDominating (padGraph m n H) S) :
    IsDominating H (restrictSet (by omega : m ≤ n) S) ∧
      (restrictSet (by omega : m ≤ n) S).card + 1 ≤ S.card := by
  have hmn' : m ≤ n := by omega
  refine ⟨?_, ?_⟩
  · intro i
    rcases hS (padIncl hmn' i) with h | ⟨u, hu, hadj⟩
    · left
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    · have hu1 : u.1 < m := by
        by_contra hcon
        exact padGraph_not_adj_mixed H (padIncl hmn' i) u i.2 (not_lt.1 hcon) hadj.symm
      right
      refine ⟨⟨u.1, hu1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hj : padIncl hmn' ⟨u.1, hu1⟩ = u := Fin.ext rfl
        rw [hj]
        exact hu
      · exact (padGraph_adj_inner H u (padIncl hmn' i) hu1 i.2).1 hadj
  · have hc : ∃ w ∈ S, m ≤ w.1 := by
      rcases hS (padCentre m n (by omega)) with h | ⟨u, hu, hadj⟩
      · exact ⟨_, h, le_refl m⟩
      · refine ⟨u, hu, ?_⟩
        by_contra hcon
        exact padGraph_not_adj_mixed H u (padCentre m n (by omega)) (not_le.1 hcon)
          (le_refl m) hadj
    obtain ⟨w, hwS, hw⟩ := hc
    have hsub : insert w ((restrictSet hmn' S).image (padIncl hmn')) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]
        exact hwS
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hi).2
    have hnot : w ∉ (restrictSet hmn' S).image (padIncl hmn') := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
      have h1 : (padIncl hmn' i).1 = w.1 := by rw [hi]
      have h2 : i.1 = w.1 := h1
      have h3 := i.2
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (padIncl_injective hmn')] at this
    exact this

end Vega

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

/-!
# Steps of the strategies of the portfolio, from the operations they make

`Vega.Portfolio` takes a linear bound for each strategy as a hypothesis. This module proves the two
kinds of bound that the strategies of Furones need, from the structure of their code:

* A strategy that is a list of operations, each of which is a pass over the vertices or a scan of
  the adjacency lists of a set of vertices (`Op`), takes at most `|ops| (n + 2m)` steps
  (`opsSteps_le`). The strategies that sweep the vertices by buckets (greedy coverage, witnesses,
  ownership, reverse delete, the tree dynamic program, the double cover, the completion and the
  pruning of `union_reprune`, the passes of `seed_and_complete`) are lists of a constant number of
  such operations: a bucket priority queue with lazy entries pushes a vertex once for the initial
  gain and once for every decrement of its gain, and the decrements happen while the adjacency list
  of a newly dominated vertex is scanned, which is one `Op.scan` of the set of dominated vertices.
* A search that stops by a work counter (the weighted swap search of `furones/weighted_search.py`)
  starts an iteration only while the counter is at most the limit, so it takes at most the
  initialization, plus the limit, plus one iteration (`capped_work_le`, `swap_steps_le`); with
  linear initialization, limit and iteration costs the work is linear.

`portfolio_steps_proved` combines them with the bound `(s + 4)(4n + 8m)` of `c0`: the steps of the
whole portfolio are at most a constant times `n + m` when every strategy is a list of at most `k i`
operations or a capped search with iterations of cost at most `d j (n + m)`.

What the module does not prove is that the Python code of a strategy is the list of operations, or
the loop with the cost, that its hypotheses name. That is read from the code and measured: the
counter of `furones/steps.py` counts every read of the graph, the work counters returned by
`union_reprune` and by the swap search count the steps made on the index lists, and
`car/car_portfolio_steps.py` reports the steps of each strategy.
-/

namespace Vega

open Finset

/-- An operation of a strategy: a pass over all vertices, or the scan of the adjacency lists of the
vertices of a set. -/
inductive Op (V : Type*) where
  | vertices : Op V
  | scan (I : Finset V) : Op V

/-- The steps of an operation: `n` for a pass over the vertices; for a scan, one for every vertex of
the set and one for every adjacency entry read. -/
def opCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Op V → ℕ
  | .vertices => Fintype.card V
  | .scan I => I.card + scanCost G I

/-- The steps of a strategy that makes the operations of the list `ops`. -/
def opsSteps {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ops : List (Op V)) : ℕ :=
  (ops.map (opCost G)).sum

/-- An operation takes at most `n + 2m` steps. -/
theorem opCost_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (op : Op V) :
    opCost G op ≤ Fintype.card V + 2 * G.edgeFinset.card := by
  cases op with
  | vertices =>
    simp only [opCost]
    omega
  | scan I =>
    simp only [opCost]
    have h1 := scanCost_le G I
    have h2 : I.card ≤ Fintype.card V := card_le_univ I
    omega

/-- A strategy that makes `|ops|` operations takes at most `|ops| (n + 2m)` steps. -/
theorem opsSteps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ops : List (Op V)) :
    opsSteps G ops ≤ ops.length * (Fintype.card V + 2 * G.edgeFinset.card) := by
  induction ops with
  | nil => simp [opsSteps]
  | cons op ops ih =>
    have h := opCost_le G op
    simp only [opsSteps, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [add_mul, one_mul]
    omega

/-- A loop that starts an iteration only while the work so far is at most `limit`, and whose
iterations cost at most `a`, does at most `limit + a` work. -/
theorem capped_work_le (cost : ℕ → ℕ) (a limit k : ℕ) (hcost : ∀ i, cost i ≤ a)
    (hstart : ∀ i < k, ∑ j ∈ range i, cost j ≤ limit) :
    ∑ j ∈ range k, cost j ≤ limit + a := by
  cases k with
  | zero => simp
  | succ k =>
    rw [sum_range_succ]
    have h1 := hstart k (Nat.lt_succ_self k)
    have h2 := hcost k
    omega

/-- The weighted swap search: an initialization of at most `c N` steps, iterations of at most `a N`
steps, each started only while the work so far is at most `b N`, where `N = n + m`. Its work is at
most `(c + b + a) N`. -/
theorem swap_steps_le (N init b a c k : ℕ) (cost : ℕ → ℕ)
    (hinit : init ≤ c * N) (hcost : ∀ i, cost i ≤ a * N)
    (hstart : ∀ i < k, init + ∑ j ∈ range i, cost j ≤ b * N) :
    init + ∑ j ∈ range k, cost j ≤ (c + b + a) * N := by
  cases k with
  | zero =>
    simp only [sum_range_zero, add_zero, add_mul]
    omega
  | succ k =>
    rw [sum_range_succ]
    have h1 := hstart k (Nat.lt_succ_self k)
    have h2 := hcost k
    simp only [add_mul]
    omega

/-- A sum of steps, each at most `d j * N`, is at most `(∑ d j) * N`. -/
theorem sum_steps_le {ι : Type*} (T : Finset ι) (steps d : ι → ℕ) (N : ℕ)
    (h : ∀ j ∈ T, steps j ≤ d j * N) :
    ∑ j ∈ T, steps j ≤ (∑ j ∈ T, d j) * N := by
  calc ∑ j ∈ T, steps j ≤ ∑ j ∈ T, d j * N := sum_le_sum h
    _ = (∑ j ∈ T, d j) * N := (sum_mul T d N).symm

/-- The steps of the portfolio are linear in `n + m`: `c0` takes at most `(s + 4)(4n + 8m)`
steps, each strategy `i` of `S` is a list of at most `k i` operations, and each search `j` of `T`
takes at most `d j (n + m)` steps (`swap_steps_le`). -/
theorem portfolio_steps_proved {V ι κ : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset ι) (ops : ι → List (Op V)) (k : ι → ℕ)
    (hk : ∀ i ∈ S, (ops i).length ≤ k i) (T : Finset κ) (work d : κ → ℕ)
    (hd : ∀ j ∈ T, work j ≤ d j * (Fintype.card V + G.edgeFinset.card))
    (s c0 : ℕ) (h0 : c0 ≤ (s + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card)) :
    c0 + ∑ i ∈ S, opsSteps G (ops i) + ∑ j ∈ T, work j ≤
      (8 * (s + 4) + ∑ i ∈ S, 2 * k i + ∑ j ∈ T, d j) *
        (Fintype.card V + G.edgeFinset.card) := by
  have hS : ∀ i ∈ S, opsSteps G (ops i) ≤
      (2 * k i) * (Fintype.card V + G.edgeFinset.card) := by
    intro i hi
    have h1 := opsSteps_le G (ops i)
    have h2 : (ops i).length * (Fintype.card V + 2 * G.edgeFinset.card) ≤
        k i * (Fintype.card V + 2 * G.edgeFinset.card) :=
      Nat.mul_le_mul_right _ (hk i hi)
    have h3 : k i * (Fintype.card V + 2 * G.edgeFinset.card) ≤
        k i * (2 * (Fintype.card V + G.edgeFinset.card)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h4 : k i * (2 * (Fintype.card V + G.edgeFinset.card)) =
        (2 * k i) * (Fintype.card V + G.edgeFinset.card) := by ring
    omega
  have A : c0 + ∑ i ∈ S, opsSteps G (ops i) ≤
      (8 * (s + 4) + ∑ i ∈ S, 2 * k i) * (Fintype.card V + G.edgeFinset.card) :=
    portfolio_steps_linear S (fun i => opsSteps G (ops i)) (fun i => 2 * k i)
      (Fintype.card V) (G.edgeFinset.card) s c0 h0 hS
  have B : ∑ j ∈ T, work j ≤ (∑ j ∈ T, d j) * (Fintype.card V + G.edgeFinset.card) :=
    sum_steps_le T work d _ hd
  have e : (8 * (s + 4) + ∑ i ∈ S, 2 * k i + ∑ j ∈ T, d j) *
      (Fintype.card V + G.edgeFinset.card) =
      (8 * (s + 4) + ∑ i ∈ S, 2 * k i) * (Fintype.card V + G.edgeFinset.card) +
        (∑ j ∈ T, d j) * (Fintype.card V + G.edgeFinset.card) := add_mul _ _ _
  rw [e]
  omega

end Vega

/-!
# The work of the bounded swap searches

`furones/weighted_search.py` runs a swap search in four segments. Each segment keeps a work counter,
starts it at the cost of its set-up (`3 (n + m)`), and runs iterations while the counter is at most
its limit; every iteration adds to the counter the quantities charged in the code. This module
defines that counter (`searchWork`), the quantities that one iteration charges (`iterCost`, with
the cost of one flip `flipCost`), and the work of a whole call (`callWork`), and proves that for
every graph, every sequence of states of the search and every way of stopping early the work is at
most `310 (n + m)`, for the budget `40 (n + m)` of the pipeline (`swapPart`).

The state of an iteration enters only through the vertices that it flips, the undominated vertex
that it samples and the set of undominated vertices whose weights it increases, and the proof holds
for all of them.
-/

namespace Vega

open Finset

/-- The work counter of a segment after `k` turns of its loop. The loop adds the cost of its
iteration while the counter is at most the limit and the other tests of the loop (stall, target,
empty set) hold; `go k = false` stands for the tests that fail, and the definition allows every
sequence of them. -/
def searchWork (init limit : ℕ) (cost : ℕ → ℕ) (go : ℕ → Bool) : ℕ → ℕ
  | 0 => init
  | k + 1 =>
    if searchWork init limit cost go k ≤ limit ∧ go k = true then
      searchWork init limit cost go k + cost k
    else searchWork init limit cost go k

/-- The counter never exceeds the larger of its start and the limit plus the cost of one
iteration. -/
theorem searchWork_le (init limit a : ℕ) (cost : ℕ → ℕ) (go : ℕ → Bool)
    (hcost : ∀ i, cost i ≤ a) (k : ℕ) :
    searchWork init limit cost go k ≤ max init (limit + a) := by
  induction k with
  | zero => simp [searchWork]
  | succ k ih =>
    simp only [searchWork]
    split_ifs with h
    · have h1 := hcost k
      have h2 := h.1
      omega
    · exact ih

/-- The data that one iteration of the search reads: the vertex `x` removed from the set, the vertex
`u` added to it, the undominated vertex `v` that is sampled, and the undominated vertices. -/
structure IterState (V : Type*) where
  x : V
  u : V
  v : V
  undom : Finset V

/-- The charge of one flip of the vertex `z`: `len(adj[y]) + 1` for `y` in the closed neighbourhood
of `z`, then `2 len(adj[z]) + 2`. -/
def flipCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) : ℕ :=
  (∑ y ∈ insert z (G.neighborFinset z), (G.degree y + 1)) + (2 * G.degree z + 2)

theorem sum_degree_succ {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ y : V, (G.degree y + 1) = 2 * G.edgeFinset.card + Fintype.card V := by
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges]
  simp

theorem flipCost_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) :
    flipCost G z ≤ 2 * G.edgeFinset.card + 3 * Fintype.card V := by
  have h1 : ∑ y ∈ insert z (G.neighborFinset z), (G.degree y + 1) ≤ ∑ y : V, (G.degree y + 1) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 := sum_degree_succ G
  have h3 := G.degree_lt_card_verts z
  unfold flipCost
  omega

/-- The charge of one iteration: the sample (at most `50` vertices), the removal and the addition
(two flips), the closed neighbourhood of the sampled vertex, the weights of the undominated
vertices, the pass every `64` iterations, and the recomputation of the scores. -/
def iterCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : IterState V) : ℕ :=
  50 + flipCost G st.x + (G.degree st.v + 1) + flipCost G st.u +
    (∑ y ∈ st.undom, (G.degree y + 1)) + Fintype.card V +
    3 * (Fintype.card V + G.edgeFinset.card)

/-- An iteration charges at most `62 (n + m)`. -/
theorem iterCost_le {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st : IterState V) :
    iterCost G st ≤ 62 * (Fintype.card V + G.edgeFinset.card) := by
  have h1 := flipCost_le G st.x
  have h2 := flipCost_le G st.u
  have h3 := G.degree_lt_card_verts st.v
  have h4 : ∑ y ∈ st.undom, (G.degree y + 1) ≤ 2 * G.edgeFinset.card + Fintype.card V := by
    calc ∑ y ∈ st.undom, (G.degree y + 1) ≤ ∑ y : V, (G.degree y + 1) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 2 * G.edgeFinset.card + Fintype.card V := sum_degree_succ G
  have h5 : 0 < Fintype.card V := Fintype.card_pos
  unfold iterCost
  omega

/-- The start of the work counter of a segment: the set-up of the search. -/
def swapInit (N : ℕ) : ℕ := 3 * N

/-- The limit of a segment for the budget `40 (n + m)`: a quarter of it. -/
def swapPart (N : ℕ) : ℕ := 10 * N

/-- The work of one call of `weighted_swap_search`: the passes over the vertices made by the call,
and for each of the four segments its own passes, its work counter and the passes after it. -/
def callWork {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (go : Fin 4 → ℕ → Bool) (st : Fin 4 → ℕ → IterState V) (fuel : Fin 4 → ℕ) : ℕ :=
  2 * Fintype.card V +
    ∑ i : Fin 4, (2 * Fintype.card V +
      searchWork (swapInit (Fintype.card V + G.edgeFinset.card))
        (swapPart (Fintype.card V + G.edgeFinset.card)) (fun k => iterCost G (st i k)) (go i)
        (fuel i) + 3 * Fintype.card V)

/-- One call of the swap search takes at most `310 (n + m)` steps, whatever the states of its
iterations and the tests that stop its loops. -/
theorem callWork_le {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (go : Fin 4 → ℕ → Bool) (st : Fin 4 → ℕ → IterState V)
    (fuel : Fin 4 → ℕ) :
    callWork G go st fuel ≤ 310 * (Fintype.card V + G.edgeFinset.card) := by
  have hseg : ∀ i : Fin 4, 2 * Fintype.card V +
      searchWork (swapInit (Fintype.card V + G.edgeFinset.card))
        (swapPart (Fintype.card V + G.edgeFinset.card)) (fun k => iterCost G (st i k)) (go i)
        (fuel i) + 3 * Fintype.card V ≤
      5 * Fintype.card V + 72 * (Fintype.card V + G.edgeFinset.card) := by
    intro i
    have h := searchWork_le (swapInit (Fintype.card V + G.edgeFinset.card))
      (swapPart (Fintype.card V + G.edgeFinset.card))
      (62 * (Fintype.card V + G.edgeFinset.card)) (fun k => iterCost G (st i k)) (go i)
      (fun k => iterCost_le G (st i k)) (fuel i)
    have hm : max (swapInit (Fintype.card V + G.edgeFinset.card))
        (swapPart (Fintype.card V + G.edgeFinset.card) +
          62 * (Fintype.card V + G.edgeFinset.card)) ≤
        72 * (Fintype.card V + G.edgeFinset.card) := by
      unfold swapInit swapPart
      omega
    omega
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hseg i)
  have hconst : ∑ _i : Fin 4, (5 * Fintype.card V + 72 * (Fintype.card V + G.edgeFinset.card)) =
      4 * (5 * Fintype.card V + 72 * (Fintype.card V + G.edgeFinset.card)) := by
    simp
  unfold callWork
  refine le_trans (Nat.add_le_add_left (hsum.trans hconst.le) _) ?_
  omega

end Vega

/-!
# The operations of every strategy of Furones

`Vega.StrategySteps` proves that a strategy that is a list of operations, each a pass over the
vertices or a scan of adjacency lists, takes at most `|ops| (n + 2m)` steps. This module writes the
list of operations of each strategy of the pipeline of `furones/polynomial.py`, in the order of the
pipeline, with a comment that names the pass of the code that each operation stands for, and proves
the bound of each (`*_steps_le`) and of the whole pipeline (`furones_steps_linear`):

| strategy | operations | code |
|---|---|---|
| `c0`, `c0_guided` | `(s + 4)(4n + 8m)` | `almost_tree.py`, `Vega.PySteps` |
| `reverse_delete_*` (4 modes) | 5 | `reverse_delete_dominating_set` |
| `closed_degree` | 6 | `greedy_closed_degree_dominating_set` |
| `max_coverage` | 8 | `greedy_max_coverage_dominating_set` |
| `low_degree_witness` | 9 | `low_degree_witness_dominating_set` |
| `medium_degree_witness` | 10 | `medium_degree_witness_dominating_set` |
| `owner_late`, `owner_early` | 11 | `order_ownership_witness_dominating_set` |
| `spanning_forest_dp` | 14 | `spanning_tree_dominating_set` |
| `baker_tscc` | 19 | `lifted_tscc_baker_dominating_set` |
| `bipartite_double_cover` | 3 | `max_cut_bipartite` |
| `four_seeds` | 53 | `seed_and_complete_dominating_set` |
| `auxiliary_fixed_layers` | 9 on `G`, 26 on the auxiliary graph | `salvador_planar_bipartite_baker_candidate` |
| `union_reprune` | 12 | `improve.union_reprune` |
| `bounded_swap_*` | `callWork`, `Vega.SwapSteps` | `weighted_search.py` |

The candidate of a strategy is validated and pruned by `record` (`recordOps`).

The lists of operations are read from the code: each scan of `Finset.univ` stands for a loop over
all vertices that reads the closed neighbourhood of each, and each scan of the chosen set `D` for a
loop over the chosen vertices. The counters of `furones/steps.py` and the work counters of
`union_reprune` and of the swap search measure the same quantities on the implementation, and
`car/car_portfolio_steps.py` checks that they do not exceed the bounds of this module. Every
strategy is linear in the strict sense: `spanning_forest_dp` builds its forest by breadth-first
search from the vertices of highest degree and uses no union-find structure.

The sizes of the sets of choices of `c0`, the size of the auxiliary graph of
`auxiliary_fixed_layers` and the work of the swap searches are not assumed: they are computed from
the definitions `guidedFamily` (`Vega.C0`), `auxNodes`, `auxEdges` (below) and `callWork`
(`Vega.SwapSteps`), and `furones_steps_linear` quantifies over all graphs and all states.
-/

namespace Vega

open Finset

/-- A pass that reads the closed neighbourhood of every vertex. -/
def scanAll (V : Type*) [Fintype V] : Op V := Op.scan Finset.univ

/-- `prune_redundant_vertices_dominating` on the set `D`: the dominator counts, the test of each
vertex of `D` and the update after a removal are three scans of the closed neighbourhoods of `D`. -/
def pruneOps {V : Type*} (D : Finset V) : List (Op V) := [Op.scan D, Op.scan D, Op.scan D]

/-- `record` of `polynomial.py`: the test that `D` dominates, its pruning, and the second test. -/
def recordOps {V : Type*} (D : Finset V) : List (Op V) :=
  [Op.scan D, Op.vertices] ++ pruneOps D ++ [Op.scan D, Op.vertices]

/-- `reverse_delete_dominating_set`: the list of vertices, the degree buckets, the dominator counts,
the test of each vertex and the update after a removal. -/
def reverseDeleteOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, scanAll V, scanAll V, Op.scan D]

/-- `greedy_closed_degree_dominating_set`: the degree buckets, the test of each vertex in the
sweep, the marking of the chosen vertices, and the pruning. -/
def closedDegreeOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, scanAll V, Op.scan D] ++ pruneOps D

/-- `greedy_max_coverage_dominating_set`: the gains, the buckets, the set of undominated vertices,
the closed neighbourhoods of the chosen vertices, one scan of the closed neighbourhood of every
vertex when it is first dominated (the decrements of the gains), and the pruning. -/
def maxCoverageOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, Op.vertices, Op.scan D, scanAll V] ++ pruneOps D

/-- `low_degree_witness_dominating_set`: the degrees, the low-degree witnesses, their scores, the
buckets, the sweep, the marking of the chosen vertices, and the pruning. -/
def lowDegreeWitnessOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, scanAll V, Op.vertices, scanAll V, Op.scan D] ++ pruneOps D

/-- `medium_degree_witness_dominating_set`: as the low-degree version, with the average degree and
the maximum score. -/
def mediumDegreeWitnessOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, scanAll V, Op.vertices, Op.vertices, scanAll V, Op.scan D] ++
    pruneOps D

/-- `order_ownership_witness_dominating_set`: the positions, the degrees, the owner of each
witness, the maximum score, the buckets, the sweep, the marking, and the pruning. -/
def ownerOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, Op.vertices, scanAll V, Op.vertices, Op.vertices, scanAll V,
    Op.scan D] ++ pruneOps D

/-- `spanning_tree_dominating_set`: the degrees, the buckets of the vertices, the breadth-first
search of the forest (the closed neighbourhoods and the marks), the vertices of the forest, the
breadth-first order of the tree dynamic program and its three passes over the vertices, the
connected components, the subgraph of each component, and `_prune_low_degree_first`. -/
def spanningForestOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, scanAll V, Op.vertices, scanAll V, Op.vertices, Op.vertices,
    Op.vertices, scanAll V, scanAll V, Op.vertices, Op.scan D, Op.scan D, Op.scan D]

/-- `lifted_tscc_baker_dominating_set`: the copy of the graph, the isolated vertices, the copy of
the cascade, four passes of the pendant and isolated cascade, the construction of the Baker graph,
the breadth-first layers, the separators, the greedy cover of the separators (two passes), the
minimisation (three passes), the lift, and the pruning. -/
def bakerOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [scanAll V, Op.vertices, scanAll V, scanAll V, scanAll V, scanAll V, scanAll V, scanAll V,
    scanAll V, Op.vertices, scanAll V, scanAll V, scanAll V, scanAll V, scanAll V,
    Op.scan D, Op.scan D, Op.scan D, Op.vertices]

/-- `max_cut_bipartite`: the weights, the breadth-first search of every component, and the
choice of the cheaper side. -/
def bipartiteOps {V : Type*} [Fintype V] : List (Op V) := [Op.vertices, scanAll V, Op.vertices]

/-- One seed of `seed_and_complete_dominating_set`: the closed neighbourhood of the seed, the
choice of the second vertex, four residual passes, the completing sweep, the pruning, and the test
(thirteen operations, two of them spare). -/
def seedOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.scan D, scanAll V, scanAll V, scanAll V, scanAll V, scanAll V, scanAll V, scanAll V,
    scanAll V, Op.scan D, Op.scan D, Op.scan D, Op.scan D]

/-- `seed_and_complete_dominating_set` with `seed_limit = 4`: the degree buckets and four seeds. -/
def fourSeedsOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices] ++ seedOps D ++ seedOps D ++ seedOps D ++ seedOps D

/-- The part of `salvador_planar_bipartite_baker_candidate` that reads the graph `G`: the copy,
the degrees, the construction of the auxiliary graph, the decoding, the vertices left undominated,
and the pruning. -/
def auxiliaryOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [scanAll V, scanAll V, scanAll V, Op.vertices, scanAll V, Op.vertices] ++ pruneOps D

/-- The neighbours of `u` that remain when `u` is processed by
`_build_salvador_planar_bipartite_auxiliary`: those that come later in the order `pos` of its loop. -/
def auxRem {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → ℕ) (u : V) : Finset V :=
  (G.neighborFinset u).filter (fun v => pos u < pos v)

/-- The incidences of the auxiliary graph: each processed edge `{u, v}` makes the incidence nodes
`x_uv` and `x_vu`. -/
def auxRemTotal {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → ℕ) : ℕ :=
  ∑ u, (auxRem G pos u).card

/-- The nodes of the auxiliary graph `B`: two for each processed edge. -/
def auxNodes {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → ℕ) : ℕ :=
  2 * auxRemTotal G pos

/-- The cyclic consistency edges of a vertex with `k` remaining neighbours: `k - 1` between
consecutive incidences, and one that closes the cycle when `k > 1`. -/
def consEdges (k : ℕ) : ℕ := if 1 < k then k else 0

/-- The edges of `B`: for each vertex, one forcing edge `{x_uv, x_vu}` for each remaining neighbour
and its consistency edges. -/
def auxEdges {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → ℕ) : ℕ :=
  ∑ u, ((auxRem G pos u).card + consEdges (auxRem G pos u).card)

theorem consEdges_le (k : ℕ) : consEdges k ≤ k := by
  unfold consEdges
  split_ifs <;> omega

/-- The processed edges are at most the adjacency entries: `∑ |rem u| ≤ ∑ deg u = 2m`. -/
theorem auxRemTotal_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → ℕ) : auxRemTotal G pos ≤ 2 * G.edgeFinset.card := by
  unfold auxRemTotal auxRem
  rw [← G.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_le_sum (fun u _ => ?_)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

theorem auxEdges_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → ℕ) : auxEdges G pos ≤ 2 * auxRemTotal G pos := by
  calc auxEdges G pos ≤ ∑ u, 2 * (auxRem G pos u).card :=
        Finset.sum_le_sum (fun u _ => by
          have := consEdges_le (auxRem G pos u).card
          omega)
    _ = 2 * auxRemTotal G pos := by
        unfold auxRemTotal
        rw [Finset.mul_sum]

/-- The steps of the `26` operations of `salvador_planar_bipartite_baker_candidate` on `B` (its
connected components, its breadth-first layers, and for each of the three candidates the sweep, the
repair, three prunings and the test): each reads at most the nodes and the adjacency entries of `B`. -/
def auxGraphSteps {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → ℕ) : ℕ :=
  26 * (auxNodes G pos + 2 * auxEdges G pos)

/-- The graph `B` has at most `4m` nodes and `4m` edges, so its `26` operations take at most `312 m`
steps, whatever the order in which the vertices are processed. -/
theorem auxGraphSteps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → ℕ) : auxGraphSteps G pos ≤ 312 * G.edgeFinset.card := by
  have h1 := auxRemTotal_le G pos
  have h2 := auxEdges_le G pos
  unfold auxGraphSteps auxNodes
  omega

/-- `improve.union_reprune`: the votes, the completion (the chosen vertices, the buckets, the
decrements, the sweep) and the pruning (the counts, the buckets, the test and the update). -/
def unionRepruneOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  [Op.vertices, Op.vertices, Op.vertices, Op.scan D, Op.vertices, scanAll V, Op.scan D,
    Op.vertices, Op.scan D, Op.vertices, Op.scan D, Op.scan D]

/-- Add the validation and the pruning of `record`. -/
def withRecord {V : Type*} (ops : List (Op V)) (D : Finset V) : List (Op V) := ops ++ recordOps D

/-- The operations of all the strategies of the pipeline that are lists of operations on `G`
(`c0`, `c0_guided` and the swap searches are bounded separately), each with its `record`. -/
def pipelineOps {V : Type*} [Fintype V] (D : Finset V) : List (Op V) :=
  withRecord (reverseDeleteOps D) D ++ withRecord (reverseDeleteOps D) D ++
  withRecord (reverseDeleteOps D) D ++ withRecord (reverseDeleteOps D) D ++
  withRecord (closedDegreeOps D) D ++ withRecord (maxCoverageOps D) D ++
  withRecord (lowDegreeWitnessOps D) D ++ withRecord (mediumDegreeWitnessOps D) D ++
  withRecord (ownerOps D) D ++ withRecord (ownerOps D) D ++
  withRecord (spanningForestOps D) D ++ withRecord (bakerOps D) D ++
  withRecord bipartiteOps D ++ withRecord (fourSeedsOps D) D ++
  withRecord (auxiliaryOps D) D ++ withRecord (unionRepruneOps D) D ++
  recordOps D ++ recordOps D ++ recordOps D ++ recordOps D

theorem opsSteps_le_of_length {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ops : List (Op V)) (k : ℕ) (h : ops.length ≤ k) :
    opsSteps G ops ≤ k * (Fintype.card V + 2 * G.edgeFinset.card) :=
  (opsSteps_le G ops).trans (Nat.mul_le_mul_right _ h)

theorem reverseDeleteOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (reverseDeleteOps D) ≤ 5 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 5 (by simp [reverseDeleteOps])

theorem closedDegreeOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (closedDegreeOps D) ≤ 6 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 6 (by simp [closedDegreeOps, pruneOps])

theorem maxCoverageOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (maxCoverageOps D) ≤ 8 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 8 (by simp [maxCoverageOps, pruneOps])

theorem lowDegreeWitnessOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (lowDegreeWitnessOps D) ≤ 9 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 9 (by simp [lowDegreeWitnessOps, pruneOps])

theorem mediumDegreeWitnessOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (mediumDegreeWitnessOps D) ≤ 10 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 10 (by simp [mediumDegreeWitnessOps, pruneOps])

theorem owner_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (ownerOps D) ≤ 11 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 11 (by simp [ownerOps, pruneOps])

theorem spanningForest_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (spanningForestOps D) ≤ 14 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 14 (by simp [spanningForestOps])

theorem baker_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (bakerOps D) ≤ 19 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 19 (by simp [bakerOps])

theorem bipartite_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    opsSteps G (bipartiteOps (V := V)) ≤ 3 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 3 (by simp [bipartiteOps])

theorem fourSeedsOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (fourSeedsOps D) ≤ 53 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 53 (by simp [fourSeedsOps, seedOps])

theorem auxiliary_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (auxiliaryOps D) ≤ 9 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 9 (by simp [auxiliaryOps, pruneOps])

theorem unionRepruneOps_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (unionRepruneOps D) ≤ 12 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 12 (by simp [unionRepruneOps])

/-- The validation and the pruning of a candidate take at most `8 (n + 2m)` steps. -/
theorem record_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    opsSteps G (recordOps D) ≤ 8 * (Fintype.card V + 2 * G.edgeFinset.card) :=
  opsSteps_le_of_length G _ 8 (by simp [recordOps, pruneOps])

theorem recordOps_length {V : Type*} (D : Finset V) : (recordOps D).length = 7 := by
  simp [recordOps, pruneOps]

theorem withRecord_length {V : Type*} (ops : List (Op V)) (D : Finset V) :
    (withRecord ops D).length = ops.length + 7 := by
  simp [withRecord, recordOps_length]

theorem reverseDeleteOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (reverseDeleteOps D).length = 5 := by simp [reverseDeleteOps]

theorem closedDegreeOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (closedDegreeOps D).length = 6 := by simp [closedDegreeOps, pruneOps]

theorem maxCoverageOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (maxCoverageOps D).length = 8 := by simp [maxCoverageOps, pruneOps]

theorem lowDegreeWitnessOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (lowDegreeWitnessOps D).length = 9 := by simp [lowDegreeWitnessOps, pruneOps]

theorem mediumDegreeWitnessOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (mediumDegreeWitnessOps D).length = 10 := by simp [mediumDegreeWitnessOps, pruneOps]

theorem ownerOps_length {V : Type*} [Fintype V] (D : Finset V) : (ownerOps D).length = 11 := by
  simp [ownerOps, pruneOps]

theorem spanningForestOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (spanningForestOps D).length = 14 := by simp [spanningForestOps]

theorem bakerOps_length {V : Type*} [Fintype V] (D : Finset V) : (bakerOps D).length = 19 := by
  simp [bakerOps]

theorem bipartiteOps_length {V : Type*} [Fintype V] : (bipartiteOps (V := V)).length = 3 := by
  simp [bipartiteOps]

theorem seedOps_length {V : Type*} [Fintype V] (D : Finset V) : (seedOps D).length = 13 := by
  simp [seedOps]

theorem fourSeedsOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (fourSeedsOps D).length = 53 := by
  simp [fourSeedsOps, seedOps_length]

theorem auxiliaryOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (auxiliaryOps D).length = 9 := by simp [auxiliaryOps, pruneOps]

theorem unionRepruneOps_length {V : Type*} [Fintype V] (D : Finset V) :
    (unionRepruneOps D).length = 12 := by simp [unionRepruneOps]

/-- The list of operations of the whole pipeline has at most `400` operations (it has `325`). -/
theorem pipelineOps_length_le {V : Type*} [Fintype V] (D : Finset V) :
    (pipelineOps D).length ≤ 400 := by
  have a1 := withRecord_length (reverseDeleteOps D) D
  have a2 := withRecord_length (closedDegreeOps D) D
  have a3 := withRecord_length (maxCoverageOps D) D
  have a4 := withRecord_length (lowDegreeWitnessOps D) D
  have a5 := withRecord_length (mediumDegreeWitnessOps D) D
  have a6 := withRecord_length (ownerOps D) D
  have a7 := withRecord_length (spanningForestOps D) D
  have a8 := withRecord_length (bakerOps D) D
  have a9 := withRecord_length (bipartiteOps (V := V)) D
  have a10 := withRecord_length (fourSeedsOps D) D
  have a11 := withRecord_length (auxiliaryOps D) D
  have a12 := withRecord_length (unionRepruneOps D) D
  have b1 := reverseDeleteOps_length D
  have b2 := closedDegreeOps_length D
  have b3 := maxCoverageOps_length D
  have b4 := lowDegreeWitnessOps_length D
  have b5 := mediumDegreeWitnessOps_length D
  have b6 := ownerOps_length D
  have b7 := spanningForestOps_length D
  have b8 := bakerOps_length D
  have b9 := bipartiteOps_length (V := V)
  have b10 := fourSeedsOps_length D
  have b11 := auxiliaryOps_length D
  have b12 := unionRepruneOps_length D
  have c := recordOps_length D
  unfold pipelineOps
  simp only [List.length_append]
  omega

/-- The steps of the whole of Furones are linear in `n + m`, for every graph, every order of the
auxiliary construction, every sequence of states of the swap searches and every way of stopping
their loops. The choices of `c0` and `c0_guided` take at most `(s + 4)(4n + 8m)` steps each
(`pyChoiceSteps_total`), the strategies that are lists of operations on `G` take at most
`400 (n + 2m)` (`pipelineOps_length_le`), the work on the auxiliary graph is at most `312 m`
(`auxGraphSteps_le`), and each of the two swap searches takes at most `310 (n + m)`
(`callWork_le`). -/
theorem furones_steps_linear {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (seeds₁ seeds₂ : List (Finset V))
    (D₁ D₂ : Finset V → Finset V) (D : Finset V) (pos : V → ℕ)
    (go₁ go₂ : Fin 4 → ℕ → Bool) (st₁ st₂ : Fin 4 → ℕ → IterState V) (fuel₁ fuel₂ : Fin 4 → ℕ) :
    (∑ I ∈ guidedFamily X seeds₁, pyChoiceSteps G X I (D₁ I)) +
      (∑ I ∈ guidedFamily X seeds₂, pyChoiceSteps G X I (D₂ I)) +
      opsSteps G (pipelineOps D) + auxGraphSteps G pos +
      callWork G go₁ st₁ fuel₁ + callWork G go₂ st₂ fuel₂ ≤
    (8 * (seeds₁.length + 4) + 8 * (seeds₂.length + 4) + 2 * 400 + 312 + 2 * 310) *
      (Fintype.card V + G.edgeFinset.card) := by
  have hc : ∀ s : ℕ, (s + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card) ≤
      8 * (s + 4) * (Fintype.card V + G.edgeFinset.card) := by
    intro s
    calc (s + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card)
        ≤ (s + 4) * (8 * (Fintype.card V + G.edgeFinset.card)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 8 * (s + 4) * (Fintype.card V + G.edgeFinset.card) := by ring
  have h1 := (pyChoiceSteps_total G X seeds₁ D₁).trans (hc seeds₁.length)
  have h2 := (pyChoiceSteps_total G X seeds₂ D₂).trans (hc seeds₂.length)
  have h3 := opsSteps_le_of_length G (pipelineOps D) 400 (pipelineOps_length_le D)
  have h4 : 400 * (Fintype.card V + 2 * G.edgeFinset.card) ≤
      2 * 400 * (Fintype.card V + G.edgeFinset.card) := by
    omega
  have h5 := auxGraphSteps_le G pos
  have h6 := callWork_le G go₁ st₁ fuel₁
  have h7 := callWork_le G go₂ st₂ fuel₂
  have e : (8 * (seeds₁.length + 4) + 8 * (seeds₂.length + 4) + 2 * 400 + 312 + 2 * 310) *
      (Fintype.card V + G.edgeFinset.card) =
      8 * (seeds₁.length + 4) * (Fintype.card V + G.edgeFinset.card) +
      8 * (seeds₂.length + 4) * (Fintype.card V + G.edgeFinset.card) +
      2 * 400 * (Fintype.card V + G.edgeFinset.card) +
      312 * (Fintype.card V + G.edgeFinset.card) +
      2 * (310 * (Fintype.card V + G.edgeFinset.card)) := by ring
  omega

end Vega

/-!
# The strategies as metered programs

`Vega.StrategyOps` bounds the steps of each strategy from a list of its operations that was read
from the Python. This module writes the strategies themselves: each is a Lean function that returns
its set and the number of steps it takes, with the loops of the Python written as folds over lists
of vertices, and the bound on its steps is proved from that function.

The meter is the one of `furones/steps.py`: reading the closed neighbourhood of `v` costs
`deg v + 1`, and a test of membership costs `1`. Where the Python tests with `all(...)`, which stops
at the first failure, the function charges the whole neighbourhood, which is an upper bound.

Two things are primitives of the model and are not written out: the bucket sort of the vertices by
degree (its order is specified by a stable sort, and its cost is charged as `4 n`, the cost of the
buckets of the Python), and the initial table of domination counts (its values are specified, and its
cost is the cost of the pass that fills it).

Written here: the pruning of `prune_redundant_vertices_dominating`, the four modes of
`reverse_delete_dominating_set` and `greedy_closed_degree_dominating_set`.
-/

namespace Vega

open Finset

/-- A loop of the Python: the step function `f` returns the new state and the steps it took. -/
noncomputable def runLoop {α V : Type*} (f : α → V → α × ℕ) (init : α) (l : List V) : α × ℕ :=
  l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) (init, 0)

theorem foldl_steps_le {α V : Type*} (f : α → V → α × ℕ) (c : V → ℕ)
    (hf : ∀ a v, (f a v).2 ≤ c v) :
    ∀ (l : List V) (p : α × ℕ),
      (l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) p).2 ≤ p.2 + (l.map c).sum := by
  intro l
  induction l with
  | nil => intro p; simp
  | cons v l ih =>
    intro p
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine le_trans (ih _) ?_
    have h := hf p.1 v
    show p.2 + (f p.1 v).2 + (l.map c).sum ≤ p.2 + (c v + (l.map c).sum)
    omega

/-- A loop whose every iteration takes at most `c v` steps takes at most `∑ c v` steps. -/
theorem runLoop_steps_le {α V : Type*} (f : α → V → α × ℕ) (c : V → ℕ)
    (hf : ∀ a v, (f a v).2 ≤ c v) (init : α) (l : List V) :
    (runLoop f init l).2 ≤ (l.map c).sum := by
  have h := foldl_steps_le f c hf l (init, 0)
  unfold runLoop
  simpa using h

/-- The closed neighbourhood of `v`. -/
noncomputable def cn {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset V :=
  insert v (G.neighborFinset v)

theorem sum_closed_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, (G.degree v + 1) ≤ 2 * G.edgeFinset.card + Fintype.card V :=
  calc ∑ v ∈ S, (G.degree v + 1) ≤ ∑ v : V, (G.degree v + 1) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    _ = 2 * G.edgeFinset.card + Fintype.card V := sum_degree_succ G

/-- A list that is a permutation of the vertices visits each vertex once. -/
theorem perm_sum {V : Type*} [DecidableEq V] [Fintype V] (l : List V)
    (h : l.Perm (Finset.univ : Finset V).toList) (f : V → ℕ) :
    (l.map f).sum = ∑ v, f v := by
  rw [(h.map f).sum_eq]
  exact Finset.sum_map_toList _ _

/-- One iteration of the deletion loop shared by `prune_redundant_vertices_dominating` and
`reverse_delete_dominating_set`: if `v` is still selected and every vertex of `N[v]` is dominated at
least twice, delete `v` and decrement the counts on `N[v]`. The iteration is charged `3 (deg v + 1)`
(the test of membership, the test of `N[v]` and the update of `N[v]`), or `1` when `v` is not
selected. -/
noncomputable def delStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Finset V × (V → ℕ)) (v : V) : (Finset V × (V → ℕ)) × ℕ :=
  if v ∈ st.1 then
    if ∀ u ∈ cn G v, 2 ≤ st.2 u then
      ((st.1.erase v, fun u => if u ∈ cn G v then st.2 u - 1 else st.2 u),
        3 * (G.degree v + 1))
    else (st, 3 * (G.degree v + 1))
  else (st, 1)

theorem delStep_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Finset V × (V → ℕ)) (v : V) :
    (delStep G a v).2 ≤ 3 * (G.degree v + 1) := by
  unfold delStep
  split_ifs <;> omega

/-- The number of vertices of `D` in `N[u]`: the table `dom_count` of the Python. -/
noncomputable def cntOf {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (u : V) : ℕ :=
  ((cn G u).filter (fun x => x ∈ D)).card

/-- The cost of filling the table: the closed neighbourhood of each vertex of `D` is read once. -/
noncomputable def countCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : ℕ :=
  ∑ v ∈ D, (G.degree v + 1)

/-- `prune_redundant_vertices_dominating`: the set after the deletions, and the steps. -/
noncomputable def prune {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : Finset V × ℕ :=
  ((runLoop (delStep G) (D, cntOf G D) D.toList).1.1,
    countCost G D + (runLoop (delStep G) (D, cntOf G D) D.toList).2)

/-- The pruning of a set takes at most `4 (n + 2m)` steps. -/
theorem prune_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    (prune G D).2 ≤ 4 * (2 * G.edgeFinset.card + Fintype.card V) := by
  have h1 := runLoop_steps_le (delStep G) (fun v => 3 * (G.degree v + 1)) (delStep_le G)
    (D, cntOf G D) D.toList
  have h2 : (D.toList.map (fun v => 3 * (G.degree v + 1))).sum =
      3 * ∑ v ∈ D, (G.degree v + 1) := by
    rw [Finset.sum_map_toList, Finset.mul_sum]
  have h3 := sum_closed_le G D
  unfold prune countCost
  dsimp only
  omega

/-- The four orders of `reverse_delete_dominating_set`. -/
inductive RDMode where
  | input
  | reverseInput
  | highDegree
  | lowDegree

/-- The order of each mode: the input order, its reverse, and the stable orders by decreasing and
by increasing degree (those of the bucket sorts of the Python). -/
noncomputable def rdOrder {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    RDMode → List V
  | .input => (Finset.univ : Finset V).toList
  | .reverseInput => (Finset.univ : Finset V).toList.reverse
  | .highDegree =>
    (Finset.univ : Finset V).toList.mergeSort (fun a b => decide (G.degree b ≤ G.degree a))
  | .lowDegree =>
    (Finset.univ : Finset V).toList.mergeSort (fun a b => decide (G.degree a ≤ G.degree b))

theorem rdOrder_perm {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (mode : RDMode) :
    (rdOrder G mode).Perm (Finset.univ : Finset V).toList := by
  cases mode
  · exact List.Perm.refl _
  · exact List.reverse_perm _
  · exact List.mergeSort_perm _ _
  · exact List.mergeSort_perm _ _

/-- The steps before the loop of `reverse_delete_dominating_set`: the order (`4 n`), the table of
counts (`n`), and its pass over the closed neighbourhoods. -/
noncomputable def rdSetupCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  4 * Fintype.card V + (Fintype.card V + ∑ v : V, (G.degree v + 1))

/-- `reverse_delete_dominating_set`: every vertex is selected and has `|N[u]|` selected vertices in
its closed neighbourhood; the loop deletes in the order of the mode. -/
noncomputable def reverseDelete {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (mode : RDMode) : Finset V × ℕ :=
  ((runLoop (delStep G) (Finset.univ, fun u => G.degree u + 1) (rdOrder G mode)).1.1,
    rdSetupCost G +
      (runLoop (delStep G) (Finset.univ, fun u => G.degree u + 1) (rdOrder G mode)).2)

/-- Every mode of `reverse_delete_dominating_set` takes at most `9 n + 8 m` steps. -/
theorem reverseDelete_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (mode : RDMode) :
    (reverseDelete G mode).2 ≤ 9 * Fintype.card V + 8 * G.edgeFinset.card := by
  have h1 := runLoop_steps_le (delStep G) (fun v => 3 * (G.degree v + 1)) (delStep_le G)
    (Finset.univ, fun u => G.degree u + 1) (rdOrder G mode)
  have h2 := perm_sum (rdOrder G mode) (rdOrder_perm G mode) (fun v => 3 * (G.degree v + 1))
  have h3 : ∑ v : V, 3 * (G.degree v + 1) = 3 * (2 * G.edgeFinset.card + Fintype.card V) := by
    rw [← Finset.mul_sum, sum_degree_succ]
  have h4 := sum_degree_succ G
  unfold reverseDelete rdSetupCost
  dsimp only
  omega

/-- The order of `greedy_closed_degree_dominating_set`: decreasing closed degree. -/
noncomputable def cdOrder {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V :=
  (Finset.univ : Finset V).toList.mergeSort (fun a b => decide (G.degree b ≤ G.degree a))

/-- One iteration of the sweep of `greedy_closed_degree_dominating_set`, with the state (the chosen
set, the dominated set): once every vertex is dominated the loop has returned (charged `1`);
otherwise `v` is chosen when `N[v]` has an undominated vertex, and `N[v]` is marked. -/
noncomputable def cdStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Finset V × Finset V) (v : V) : (Finset V × Finset V) × ℕ :=
  if st.2.card = Fintype.card V then (st, 1)
  else if ∀ u ∈ cn G v, u ∈ st.2 then (st, G.degree v + 1)
  else ((insert v st.1, st.2 ∪ cn G v), 2 * (G.degree v + 1))

theorem cdStep_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Finset V × Finset V) (v : V) :
    (cdStep G a v).2 ≤ 2 * (G.degree v + 1) := by
  unfold cdStep
  split_ifs <;> omega

/-- The sweep of `greedy_closed_degree_dominating_set`. -/
noncomputable def cdSweep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (Finset V × Finset V) × ℕ :=
  runLoop (cdStep G) ((∅ : Finset V), (∅ : Finset V)) (cdOrder G)

/-- `greedy_closed_degree_dominating_set`: the buckets (`4 n`), the sweep, and the pruning. -/
noncomputable def closedDegree {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V × ℕ :=
  ((prune G (cdSweep G).1.1).1,
    4 * Fintype.card V + (cdSweep G).2 + (prune G (cdSweep G).1.1).2)

theorem cdOrder_perm {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (cdOrder G).Perm (Finset.univ : Finset V).toList :=
  List.mergeSort_perm _ _

/-- `greedy_closed_degree_dominating_set` takes at most `10 n + 12 m` steps. -/
theorem closedDegree_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (closedDegree G).2 ≤ 10 * Fintype.card V + 12 * G.edgeFinset.card := by
  have h1 := runLoop_steps_le (cdStep G) (fun v => 2 * (G.degree v + 1)) (cdStep_le G)
    ((∅ : Finset V), (∅ : Finset V)) (cdOrder G)
  have h2 := perm_sum (cdOrder G) (cdOrder_perm G) (fun v => 2 * (G.degree v + 1))
  have h3 : ∑ v : V, 2 * (G.degree v + 1) = 2 * (2 * G.edgeFinset.card + Fintype.card V) := by
    rw [← Finset.mul_sum, sum_degree_succ]
  have h4 := prune_steps_le G (cdSweep G).1.1
  unfold closedDegree
  dsimp only
  unfold cdSweep at h4 ⊢
  omega

end Vega

/-!
# The score sweeps as metered programs

`low_degree_witness_dominating_set`, `medium_degree_witness_dominating_set` and
`order_ownership_witness_dominating_set` (both modes) share the shape of
`greedy_closed_degree_dominating_set` (`Vega.Metered`): a score of every vertex, the vertices in
buckets of decreasing score (a stable order), the coverage sweep of `cdStep`, and the pruning. Only
the score and the cost of computing it differ. The meter and the primitives are those of
`Vega.Metered`; the cost of computing a score is the cost of the loop of the Python that fills it.
-/

namespace Vega

open Finset

/-- The vertices by decreasing score, ties in input order (the buckets of the Python). -/
noncomputable def sweepOrder {V : Type*} [DecidableEq V] [Fintype V] (score : V → ℕ) : List V :=
  (Finset.univ : Finset V).toList.mergeSort (fun a b => decide (score b ≤ score a))

theorem sweepOrder_perm {V : Type*} [DecidableEq V] [Fintype V] (score : V → ℕ) :
    (sweepOrder score).Perm (Finset.univ : Finset V).toList :=
  List.mergeSort_perm _ _

/-- The coverage sweep over the order of the scores. -/
noncomputable def sweepRun {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (score : V → ℕ) : (Finset V × Finset V) × ℕ :=
  runLoop (cdStep G) ((∅ : Finset V), (∅ : Finset V)) (sweepOrder score)

/-- The shape of the four strategies: the steps of computing the scores (`setup`), the buckets
(`4 n`), the sweep, and the pruning. -/
noncomputable def scoreSweep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (score : V → ℕ) (setup : ℕ) : Finset V × ℕ :=
  ((prune G (sweepRun G score).1.1).1,
    setup + 4 * Fintype.card V + (sweepRun G score).2 + (prune G (sweepRun G score).1.1).2)

/-- A score sweep takes at most `setup + 10 n + 12 m` steps, for every score. -/
theorem scoreSweep_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (score : V → ℕ) (setup : ℕ) :
    (scoreSweep G score setup).2 ≤ setup + 10 * Fintype.card V + 12 * G.edgeFinset.card := by
  have h1 := runLoop_steps_le (cdStep G) (fun v => 2 * (G.degree v + 1)) (cdStep_le G)
    ((∅ : Finset V), (∅ : Finset V)) (sweepOrder score)
  have h2 := perm_sum (sweepOrder score) (sweepOrder_perm score) (fun v => 2 * (G.degree v + 1))
  have h3 : ∑ v : V, 2 * (G.degree v + 1) = 2 * (2 * G.edgeFinset.card + Fintype.card V) := by
    rw [← Finset.mul_sum, sum_degree_succ]
  have h4 := prune_steps_le G (sweepRun G score).1.1
  unfold scoreSweep
  dsimp only
  unfold sweepRun at h4 ⊢
  omega

/-- The steps of the loop over the witnesses (the vertices of degree at most `thr`): the closed
neighbourhood of each. -/
noncomputable def witLoop {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (thr : ℕ) : ℕ :=
  ∑ w ∈ (Finset.univ : Finset V).filter (fun w => G.degree w ≤ thr), (G.degree w + 1)

theorem witLoop_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (thr : ℕ) :
    witLoop G thr ≤ 2 * G.edgeFinset.card + Fintype.card V :=
  sum_closed_le G _

/-- The score of `v` for the witnesses of degree at most `thr`: one if `v` is a witness, plus one
for each witness among its neighbours. -/
noncomputable def witScore {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (thr : ℕ) (v : V) : ℕ :=
  (if G.degree v ≤ thr then 1 else 0) +
    ((G.neighborFinset v).filter (fun w => G.degree w ≤ thr)).card

/-- `low_degree_witness_dominating_set`: the witnesses have degree at most two. The setup is the
degrees, the set of witnesses and the table of scores (`3 n`), and the loop over the witnesses. -/
noncomputable def lowDegreeWitness {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V × ℕ :=
  scoreSweep G (witScore G 2) (3 * Fintype.card V + witLoop G 2)

theorem lowDegreeWitness_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (lowDegreeWitness G).2 ≤ 14 * Fintype.card V + 14 * G.edgeFinset.card := by
  have h1 := scoreSweep_steps_le G (witScore G 2) (3 * Fintype.card V + witLoop G 2)
  have h2 := witLoop_le G 2
  unfold lowDegreeWitness
  omega

/-- The threshold of the medium-degree and ownership strategies: the average degree, at least two. -/
noncomputable def avgThreshold {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  max 2 ((2 * G.edgeFinset.card) / max 1 (Fintype.card V))

/-- `medium_degree_witness_dominating_set`: the setup is the average degree, the degrees, the
witnesses, the table of scores and its maximum (`6 n`), and the loop over the witnesses; with no
witness the function returns the empty set after the setup. -/
noncomputable def mediumDegreeWitness {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V × ℕ :=
  if ((Finset.univ : Finset V).filter (fun w => G.degree w ≤ avgThreshold G)).Nonempty then
    scoreSweep G (witScore G (avgThreshold G)) (6 * Fintype.card V + witLoop G (avgThreshold G))
  else (∅, 6 * Fintype.card V + witLoop G (avgThreshold G))

theorem mediumDegreeWitness_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (mediumDegreeWitness G).2 ≤ 17 * Fintype.card V + 14 * G.edgeFinset.card := by
  have h1 := scoreSweep_steps_le G (witScore G (avgThreshold G))
    (6 * Fintype.card V + witLoop G (avgThreshold G))
  have h2 := witLoop_le G (avgThreshold G)
  unfold mediumDegreeWitness
  split_ifs
  · omega
  · dsimp only
    omega

/-- The two ownership orders of `order_ownership_witness_dominating_set`. -/
inductive OwnerMode where
  | late
  | early

/-- The owner of the witness `w`: among the vertices of `N[w]` of degree above the threshold, the
one of the latest (or earliest) position; none when there is no such vertex. -/
noncomputable def ownerOf {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (thr : ℕ) (pos : V → ℕ) : OwnerMode → V → Option V
  | .late, w =>
    if h : ((cn G w).filter (fun v => thr < G.degree v)).Nonempty then
      some (Classical.choose (Finset.exists_max_image _ pos h))
    else none
  | .early, w =>
    if h : ((cn G w).filter (fun v => thr < G.degree v)).Nonempty then
      some (Classical.choose (Finset.exists_min_image _ pos h))
    else none

/-- The score of `v`: the number of witnesses that it owns. -/
noncomputable def ownerScore {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (thr : ℕ) (pos : V → ℕ) (mode : OwnerMode) (v : V) : ℕ :=
  ((Finset.univ : Finset V).filter
    (fun w => G.degree w ≤ thr ∧ ownerOf G thr pos mode w = some v)).card

/-- `order_ownership_witness_dominating_set`, for any numbering `pos` of the vertices (the position
in the input order): the setup is the list of vertices, the positions, the degrees, the threshold,
the table of scores and its maximum (`6 n`), the test of every vertex (`n`), and the closed
neighbourhood of each witness. -/
noncomputable def ownerWitness {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → ℕ) (mode : OwnerMode) : Finset V × ℕ :=
  scoreSweep G (ownerScore G (avgThreshold G) pos mode)
    (7 * Fintype.card V + witLoop G (avgThreshold G))

theorem ownerWitness_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → ℕ) (mode : OwnerMode) :
    (ownerWitness G pos mode).2 ≤ 18 * Fintype.card V + 14 * G.edgeFinset.card := by
  have h1 := scoreSweep_steps_le G (ownerScore G (avgThreshold G) pos mode)
    (7 * Fintype.card V + witLoop G (avgThreshold G))
  have h2 := witLoop_le G (avgThreshold G)
  unfold ownerWitness
  omega

end Vega

/-!
# Breadth-first search as a metered program

`degree_first_spanning_forest` and `max_cut_bipartite` run a breadth-first search from every
unvisited vertex. This module writes the search of the Python (a queue that grows while it is
read, the neighbours not yet seen appended in one scan of the adjacency list) and proves that all
the searches of a traversal take at most `n + 2m + n` steps together.

The proof is by a potential: `unseen G S` is the sum of `deg v + 1` over the vertices not in `S`.
Reading the adjacency list of `x` costs `deg x + 1`, and marks the neighbours not yet seen, whose
terms leave the potential and enter the queue; so `steps + unseen + queue` never grows.

The state that the search carries (`β`: the edges of the forest, the sides of a bipartition) is
updated once for each scanned adjacency entry and has no cost of its own beyond that scan.
-/

namespace Vega

open Finset

/-- The sum of `deg v + 1` over the vertices that are not in `S`. -/
noncomputable def unseen {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ∑ y : V, if y ∈ S then 0 else G.degree y + 1

theorem unseen_union {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S nw : Finset V) (h : ∀ y ∈ nw, y ∉ S) :
    unseen G (S ∪ nw) + ∑ y ∈ nw, (G.degree y + 1) = unseen G S := by
  have h1 : ∑ y ∈ nw, (G.degree y + 1) = ∑ y : V, if y ∈ nw then G.degree y + 1 else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext y
    simp
  rw [h1]
  unfold unseen
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hy : y ∈ nw
  · have hs := h y hy
    simp [hy, hs]
  · by_cases hs : y ∈ S <;> simp [hy, hs]

theorem unseen_insert {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (r : V) (hr : r ∉ S) :
    unseen G (insert r S) + (G.degree r + 1) = unseen G S := by
  have h := unseen_union G S {r} (by
    intro y hy
    rw [Finset.mem_singleton] at hy
    rw [hy]
    exact hr)
  rw [Finset.sum_singleton] at h
  have e : insert r S = S ∪ {r} := by
    ext y
    simp
  rw [e]
  exact h

theorem unseen_empty {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    unseen G (∅ : Finset V) = 2 * G.edgeFinset.card + Fintype.card V := by
  unfold unseen
  simpa using sum_degree_succ G

/-- The vertices that one scan of the adjacency list of `x` adds to the queue: the neighbours that
are not yet seen. -/
noncomputable def bfsNew {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seen : Finset V) (x : V) : Finset V :=
  (G.neighborFinset x).filter (fun y => y ∉ seen)

/-- The state after the scan of `x`: the neighbours are marked and queued, and the state `b` is
updated for each adjacency entry (`new` tells whether the neighbour was unseen). -/
noncomputable def bfsNext {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (edge : β → V → V → Bool → β) (seen : Finset V) (x : V) (q : List V) (b : β) :
    Finset V × List V × β :=
  (seen ∪ bfsNew G seen x, q ++ (bfsNew G seen x).toList,
    (G.neighborFinset x).toList.foldl (fun b y => edge b x y (decide (y ∉ seen))) b)

/-- The loop `for x in queue` of the Python, run for at most `k` pops: a pop reads the adjacency
list of `x` (`deg x + 1` steps). -/
noncomputable def bfsRun {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (edge : β → V → V → Bool → β) : ℕ → Finset V × List V × β → (Finset V × List V × β) × ℕ
  | 0, s => (s, 0)
  | _ + 1, (seen, [], b) => ((seen, [], b), 0)
  | k + 1, (seen, x :: q, b) =>
    ((bfsRun G edge k (bfsNext G edge seen x q b)).1,
      (bfsRun G edge k (bfsNext G edge seen x q b)).2 + (G.degree x + 1))

theorem bfsNext_potential {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (edge : β → V → V → Bool → β) (seen : Finset V) (x : V) (q : List V)
    (b : β) :
    unseen G (bfsNext G edge seen x q b).1 +
        ((bfsNext G edge seen x q b).2.1.map (fun v => G.degree v + 1)).sum =
      unseen G seen + (q.map (fun v => G.degree v + 1)).sum := by
  have h := unseen_union G seen (bfsNew G seen x) (fun y hy => (Finset.mem_filter.1 hy).2)
  unfold bfsNext
  dsimp only
  rw [List.map_append, List.sum_append, Finset.sum_map_toList]
  omega

/-- Along the loop, `steps + unseen + queue` does not grow. -/
theorem bfsRun_steps_le {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (edge : β → V → V → Bool → β) :
    ∀ (k : ℕ) (s : Finset V × List V × β),
      (bfsRun G edge k s).2 + unseen G (bfsRun G edge k s).1.1 ≤
        unseen G s.1 + (s.2.1.map (fun v => G.degree v + 1)).sum := by
  intro k
  induction k with
  | zero => intro s; simp [bfsRun]
  | succ k ih =>
    rintro ⟨seen, q, b⟩
    cases q with
    | nil => simp [bfsRun]
    | cons x q =>
      have h1 := ih (bfsNext G edge seen x q b)
      have h2 := bfsNext_potential G edge seen x q b
      simp only [bfsRun, List.map_cons, List.sum_cons]
      omega

/-- The search from `root` (marked first), for at most `n` pops, as every vertex is queued once. -/
noncomputable def bfsFrom {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (edge : β → V → V → Bool → β) (st : Finset V × β) (root : V) :
    (Finset V × List V × β) × ℕ :=
  bfsRun G edge (Fintype.card V) (insert root st.1, [root], st.2)

/-- One iteration of the loop over the roots: a root already seen costs `1`; otherwise a search
runs from it. -/
noncomputable def bfsStep {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (edge : β → V → V → Bool → β) (st : Finset V × β) (root : V) : (Finset V × β) × ℕ :=
  if root ∈ st.1 then (st, 1)
  else (((bfsFrom G edge st root).1.1, (bfsFrom G edge st root).1.2.2),
    (bfsFrom G edge st root).2 + 1)

theorem bfsStep_potential {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (edge : β → V → V → Bool → β) (st : Finset V × β) (root : V) :
    (bfsStep G edge st root).2 + unseen G (bfsStep G edge st root).1.1 ≤ unseen G st.1 + 1 := by
  unfold bfsStep
  split_ifs with h
  · dsimp only
    omega
  · have h1 := bfsRun_steps_le G edge (Fintype.card V) (insert root st.1, [root], st.2)
    have h2 := unseen_insert G st.1 root h
    have h3 : (([root] : List V).map (fun v => G.degree v + 1)).sum = G.degree root + 1 := by
      simp
    unfold bfsFrom
    dsimp only at h1 ⊢
    omega

/-- A loop whose iterations keep `steps + φ ≤ φ + 1` takes at most `φ + length` steps. -/
theorem foldl_potential_le {α V : Type*} (f : α → V → α × ℕ) (φ : α → ℕ)
    (hf : ∀ a v, (f a v).2 + φ (f a v).1 ≤ φ a + 1) :
    ∀ (l : List V) (p : α × ℕ),
      (l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) p).2 +
          φ (l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) p).1 ≤
        p.2 + φ p.1 + l.length := by
  intro l
  induction l with
  | nil => intro p; simp
  | cons v l ih =>
    intro p
    simp only [List.foldl_cons, List.length_cons]
    refine le_trans (ih _) ?_
    have h := hf p.1 v
    show p.2 + (f p.1 v).2 + φ (f p.1 v).1 + l.length ≤ p.2 + φ p.1 + (l.length + 1)
    omega

/-- The traversal: a search from every root of `roots` not yet seen. -/
noncomputable def bfsAll {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (edge : β → V → V → Bool → β) (b0 : β) (roots : List V) : (Finset V × β) × ℕ :=
  runLoop (bfsStep G edge) ((∅ : Finset V), b0) roots

/-- All the searches of a traversal take at most `2m + 2n` steps together, whatever the state that
they carry and the roots (at most `n` of them). -/
theorem bfsAll_steps_le {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (edge : β → V → V → Bool → β) (b0 : β) (roots : List V)
    (hr : roots.length ≤ Fintype.card V) :
    (bfsAll G edge b0 roots).2 ≤ 2 * G.edgeFinset.card + 2 * Fintype.card V := by
  have h := foldl_potential_le (bfsStep G edge) (fun st => unseen G st.1)
    (fun a v => bfsStep_potential G edge a v) roots (((∅ : Finset V), b0), 0)
  have h0 := unseen_empty G
  unfold bfsAll runLoop
  dsimp only at h
  omega

/-- `degree_first_spanning_forest`: the edges of the forest. The roots are taken by decreasing degree
(`sweepOrder`, the buckets of the Python); the setup is the degrees, the buckets and the nodes of the
forest (`6 n`). -/
noncomputable def degreeFirstForest {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Sym2 V) × ℕ :=
  ((bfsAll G (fun (t : Finset (Sym2 V)) x y new => if new then insert s(x, y) t else t)
      (∅ : Finset (Sym2 V)) (sweepOrder (fun v => G.degree v))).1.2,
    6 * Fintype.card V +
      (bfsAll G (fun (t : Finset (Sym2 V)) x y new => if new then insert s(x, y) t else t)
        (∅ : Finset (Sym2 V)) (sweepOrder (fun v => G.degree v))).2)

theorem sweepOrder_length {V : Type*} [DecidableEq V] [Fintype V] (score : V → ℕ) :
    (sweepOrder score).length = Fintype.card V := by
  rw [(sweepOrder_perm score).length_eq, Finset.length_toList, Finset.card_univ]

/-- The forest takes at most `8 n + 2 m` steps. -/
theorem degreeFirstForest_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (degreeFirstForest G).2 ≤ 8 * Fintype.card V + 2 * G.edgeFinset.card := by
  have h := bfsAll_steps_le G
    (fun (t : Finset (Sym2 V)) x y new => if new then insert s(x, y) t else t)
    (∅ : Finset (Sym2 V)) (sweepOrder (fun v => G.degree v)) (le_of_eq (sweepOrder_length (fun v => G.degree v)))
  unfold degreeFirstForest
  dsimp only
  omega

/-- The side of the bipartition and the flag of a conflict, updated at each adjacency entry of the
search of `max_cut_bipartite`: an unseen neighbour takes the other side; a seen neighbour on the
same side is a conflict. (The Python keeps the flag per component; the steps are the same.) -/
noncomputable def sideEdge {V : Type*} [DecidableEq V] :
    (V → Bool) × Bool → V → V → Bool → (V → Bool) × Bool :=
  fun b x y new =>
    if new then (Function.update b.1 y (!b.1 x), b.2) else (b.1, b.2 || decide (b.1 y = b.1 x))

/-- `max_cut_bipartite`: the search from every vertex in input order, then the selection of the
cheaper side of each component. The selection reads each vertex of each part at most three times
(the sums of the two parts, the minimum, the update of the chosen set): it is charged `3 n`, with
the weights (`n`) and the sets `seen` and `chosen` (`n`), and its output is not written out here. -/
noncomputable def bipartitePass {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ((V → Bool) × Bool) × ℕ :=
  ((bfsAll G (sideEdge (V := V)) ((fun _ => false), false) (Finset.univ : Finset V).toList).1.2,
    5 * Fintype.card V +
      (bfsAll G (sideEdge (V := V)) ((fun _ => false), false) (Finset.univ : Finset V).toList).2)

/-- The bipartite pass takes at most `7 n + 2 m` steps. -/
theorem bipartitePass_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (bipartitePass G).2 ≤ 7 * Fintype.card V + 2 * G.edgeFinset.card := by
  have h := bfsAll_steps_le G (sideEdge (V := V)) ((fun _ => false), false)
    (Finset.univ : Finset V).toList (by simp)
  unfold bipartitePass
  dsimp only
  omega

end Vega

/-!
# The steps of `baker_tscc`

`lifted_tscc_baker_dominating_set` copies the graph, removes the isolated vertices, reduces it to
the kernel with the pendant and isolated rules, runs `baker_ptas` on the kernel with window `k = 1`
(`BAKER_EPSILON = 1`), lifts the solution and prunes it. The steps of `baker_ptas` are taken from
the cited bound of Baker (`BakerSteps`, `Vega.CitedResults`); the other passes are the operations of
`bakerOps` (`Vega.StrategyOps`), which also count, in the list, the passes of the construction of
the Baker graph, so the sum is an upper bound.
-/

namespace Vega

/-- The steps of `baker_tscc` with its validation: the list of operations of the strategy and of
`record`, and `baker_ptas` on a kernel of at most `n` vertices with window `1`, by the cited bound
of Baker. -/
theorem bakerStrategy_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (bakerSteps : ℕ → ℕ → ℕ) (c nK : ℕ)
    (hB : BakerSteps bakerSteps c) (hK : nK ≤ Fintype.card V) :
    opsSteps G (withRecord (bakerOps D) D) + bakerSteps nK 1 ≤
      26 * (Fintype.card V + 2 * G.edgeFinset.card) + c * (8 ^ 1 * 1 * Fintype.card V) := by
  have h1 := opsSteps_le_of_length G (withRecord (bakerOps D) D) 26
    (by rw [withRecord_length, bakerOps_length])
  have h2 := hB nK 1
  have h3 : c * (8 ^ 1 * 1 * nK) ≤ c * (8 ^ 1 * 1 * Fintype.card V) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK)
  exact Nat.add_le_add h1 (h2.trans h3)

end Vega

/-!
# `spanning_forest_dp` as a metered program

`spanning_tree_dominating_set` builds the forest `T` (`degree_first_spanning_forest`, written in
`Vega.MeteredBfs`), solves the minimum dominating set of `T` by a dynamic program, finds the
connected components of `G`, and prunes the solution in each component, dropping low-degree vertices
first.

The dynamic program (`tree_minimum_dominating_set`) is a breadth-first search of `T`, then loops over
the vertices of the search order, each reading the children of the vertex once (so `n - 1` entries in
all): the search is written (`bfsAll`), and the loops are charged `6 n` in all (the table of
children, its filling, the pass that computes the three states of each vertex, and the pass that
reconstructs the set, each reading every vertex and every child once). The forest is a parameter
`T ≤ G` (a graph on the same vertices whose edges are edges of `G`), and so is the set `S` that the
dynamic program returns: the bound holds for all of them.
-/

namespace Vega

open Finset

/-- `tree_minimum_dominating_set` on the forest `T`: a breadth-first search from every vertex, and
`6 n` for the loops over the order. -/
noncomputable def treeDpSteps {V : Type*} [DecidableEq V] [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] : ℕ :=
  (bfsAll T (fun (_ : Unit) _ _ _ => ()) () (Finset.univ : Finset V).toList).2 +
    6 * Fintype.card V

/-- The dynamic program on a forest `T` whose edges are edges of `G` takes at most `8 n + 2 m`
steps. -/
theorem treeDpSteps_le {V : Type*} [DecidableEq V] [Fintype V] (G T : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hT : T ≤ G) :
    treeDpSteps T ≤ 8 * Fintype.card V + 2 * G.edgeFinset.card := by
  have h := bfsAll_steps_le T (fun (_ : Unit) _ _ _ => ()) ()
    (Finset.univ : Finset V).toList (by simp)
  have h2 : T.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hT)
  unfold treeDpSteps
  omega

/-- The order of the pruning of `_prune_low_degree_first`: the chosen vertices by increasing degree. -/
noncomputable def lowOrder {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : List V :=
  D.toList.mergeSort (fun a b => decide (G.degree a ≤ G.degree b))

theorem lowOrder_sum {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (f : V → ℕ) :
    ((lowOrder G D).map f).sum = ∑ v ∈ D, f v := by
  have h := (List.mergeSort_perm D.toList (fun a b => decide (G.degree a ≤ G.degree b))).map f
  unfold lowOrder
  rw [h.sum_eq]
  exact Finset.sum_map_toList _ _

/-- `_prune_low_degree_first`: the pruning loop in the order of increasing degree. The buckets (up to
the maximum degree of `D`, at most `n`) and their filling (`|D| ≤ n`) are charged `2 n`. -/
noncomputable def pruneLow {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : Finset V × ℕ :=
  ((runLoop (delStep G) (D, cntOf G D) (lowOrder G D)).1.1,
    countCost G D + 2 * Fintype.card V +
      (runLoop (delStep G) (D, cntOf G D) (lowOrder G D)).2)

/-- The pruning takes at most `8 m + 6 n` steps. -/
theorem pruneLow_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    (pruneLow G D).2 ≤ 8 * G.edgeFinset.card + 6 * Fintype.card V := by
  have h1 := runLoop_steps_le (delStep G) (fun v => 3 * (G.degree v + 1)) (delStep_le G)
    (D, cntOf G D) (lowOrder G D)
  have h2 := lowOrder_sum G D (fun v => 3 * (G.degree v + 1))
  have h3 : ∑ v ∈ D, 3 * (G.degree v + 1) = 3 * ∑ v ∈ D, (G.degree v + 1) := by
    rw [Finset.mul_sum]
  have h4 := sum_closed_le G D
  unfold pruneLow countCost
  dsimp only
  omega

/-- The steps of `spanning_tree_dominating_set`: the forest, the dynamic program on it, the
components of `G` (a traversal), the intersection of the solution with each component and the
subgraph of the component (`3 n`), and the pruning. -/
noncomputable def spanningForestSteps {V : Type*} [DecidableEq V] [Fintype V] (G T : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel T.Adj] (S : Finset V) : ℕ :=
  (degreeFirstForest G).2 + treeDpSteps T +
    (bfsAll G (fun (_ : Unit) _ _ _ => ()) () (Finset.univ : Finset V).toList).2 +
    3 * Fintype.card V + (pruneLow G S).2

/-- `spanning_forest_dp` takes at most `27 n + 14 m` steps, whatever the forest `T ≤ G` and the set
`S` returned by the dynamic program. -/
theorem spanningForestSteps_le {V : Type*} [DecidableEq V] [Fintype V] (G T : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hT : T ≤ G) (S : Finset V) :
    spanningForestSteps G T S ≤ 27 * Fintype.card V + 14 * G.edgeFinset.card := by
  have h1 := degreeFirstForest_steps_le G
  have h2 := treeDpSteps_le G T hT
  have h3 := bfsAll_steps_le G (fun (_ : Unit) _ _ _ => ()) ()
    (Finset.univ : Finset V).toList (by simp)
  have h4 := pruneLow_steps_le G S
  unfold spanningForestSteps
  omega

/-- The edges of `degree_first_spanning_forest` are edges of `G`: a property of the state that the
search carries, kept by every update made for an adjacent pair, holds at the end of the traversal. -/
theorem foldl_inv {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : β → Prop) (edge : β → V → V → Bool → β)
    (hedge : ∀ b x y new, G.Adj x y → P b → P (edge b x y new)) (x : V) (seen : Finset V) :
    ∀ (l : List V), (∀ y ∈ l, G.Adj x y) → ∀ b, P b →
      P (l.foldl (fun b y => edge b x y (decide (y ∉ seen))) b) := by
  intro l
  induction l with
  | nil => intro _ b hb; exact hb
  | cons y l ih =>
    intro hl b hb
    simp only [List.foldl_cons]
    exact ih (fun z hz => hl z (by simp [hz])) _
      (hedge b x y _ (hl y (by simp)) hb)

theorem bfsNext_inv {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : β → Prop) (edge : β → V → V → Bool → β)
    (hedge : ∀ b x y new, G.Adj x y → P b → P (edge b x y new)) (seen : Finset V) (x : V)
    (q : List V) (b : β) (hb : P b) : P (bfsNext G edge seen x q b).2.2 := by
  unfold bfsNext
  dsimp only
  exact foldl_inv G P edge hedge x seen _ (fun y hy => by
    have h := Finset.mem_toList.1 hy
    simpa using h) b hb

theorem bfsRun_inv {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : β → Prop) (edge : β → V → V → Bool → β)
    (hedge : ∀ b x y new, G.Adj x y → P b → P (edge b x y new)) :
    ∀ (k : ℕ) (s : Finset V × List V × β), P s.2.2 → P (bfsRun G edge k s).1.2.2 := by
  intro k
  induction k with
  | zero => intro s hs; simpa [bfsRun] using hs
  | succ k ih =>
    rintro ⟨seen, q, b⟩ hs
    cases q with
    | nil => simpa [bfsRun] using hs
    | cons x q =>
      simp only [bfsRun]
      exact ih _ (bfsNext_inv G P edge hedge seen x q b hs)

theorem bfsStep_inv {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : β → Prop) (edge : β → V → V → Bool → β)
    (hedge : ∀ b x y new, G.Adj x y → P b → P (edge b x y new)) (st : Finset V × β) (root : V)
    (h : P st.2) : P (bfsStep G edge st root).1.2 := by
  unfold bfsStep
  split_ifs with hr
  · exact h
  · exact bfsRun_inv G P edge hedge (Fintype.card V) (insert root st.1, [root], st.2) h

theorem bfsAll_inv {V β : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : β → Prop) (edge : β → V → V → Bool → β)
    (hedge : ∀ b x y new, G.Adj x y → P b → P (edge b x y new)) (b0 : β) (hb0 : P b0)
    (roots : List V) : P (bfsAll G edge b0 roots).1.2 := by
  have key : ∀ (l : List V) (p : (Finset V × β) × ℕ), P p.1.2 →
      P (l.foldl (fun q v => ((bfsStep G edge q.1 v).1, q.2 + (bfsStep G edge q.1 v).2)) p).1.2 := by
    intro l
    induction l with
    | nil => intro p hp; exact hp
    | cons v l ih =>
      intro p hp
      simp only [List.foldl_cons]
      exact ih _ (bfsStep_inv G P edge hedge p.1 v hp)
  unfold bfsAll runLoop
  exact key roots _ hb0

/-- Every edge of the forest of `degree_first_spanning_forest` is an edge of `G`. -/
theorem degreeFirstForest_edges {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∀ e ∈ (degreeFirstForest G).1, e ∈ G.edgeSet := by
  have h := bfsAll_inv G (fun t : Finset (Sym2 V) => ∀ e ∈ t, e ∈ G.edgeSet)
    (fun (t : Finset (Sym2 V)) x y new => if new then insert s(x, y) t else t)
    (by
      intro b x y new hxy hb e he
      split_ifs at he with hn
      · rcases Finset.mem_insert.1 he with rfl | he'
        · simpa using hxy
        · exact hb e he'
      · exact hb e he)
    (∅ : Finset (Sym2 V)) (by intro e he; simp at he)
    (sweepOrder (fun v => G.degree v))
  exact h

/-- The forest of `degree_first_spanning_forest` as a graph on `V`. -/
noncomputable def forestGraph {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∈ (degreeFirstForest G).1}

/-- The forest is a subgraph of `G`. -/
theorem forestGraph_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : forestGraph G ≤ G := by
  intro a b hab
  unfold forestGraph at hab
  rw [SimpleGraph.fromEdgeSet_adj] at hab
  have h := degreeFirstForest_edges G _ (show s(a, b) ∈ (degreeFirstForest G).1 from hab.1)
  simpa using h

/-- `spanning_forest_dp` on the forest that `degree_first_spanning_forest` builds takes at most
`27 n + 14 m` steps, whatever the set `S` returned by the dynamic program. -/
theorem spanningForest_forest_steps_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (forestGraph G).Adj] (S : Finset V) :
    spanningForestSteps G (forestGraph G) S ≤ 27 * Fintype.card V + 14 * G.edgeFinset.card :=
  spanningForestSteps_le G (forestGraph G) (forestGraph_le G) S

end Vega

/-!
# `four_seeds` as a metered program

`seed_and_complete_dominating_set` with `seed_limit = 4` takes the four vertices of largest closed
degree as seeds. For each seed it marks `N[seed]`, makes one pass over the vertices to find the one
of largest gain (the number of undominated vertices of its closed neighbourhood), adds it, makes up
to four more such passes, completes with the sweep of `cdStep` if the set does not yet dominate,
prunes, and tests the result; it returns at once for a set of at most two vertices, and otherwise
the smallest set.

A pass over the vertices reads the closed neighbourhood of each: it is charged `2 (deg v + 1)`
(the neighbourhood, and the test of membership). The residual passes of the Python stop at the first
pass that adds nothing; here the later passes are run and add nothing, which only adds steps. The
test `nx.is_dominating_set` is charged `4 n + 2 m`.
-/

namespace Vega

open Finset

/-- One iteration of a pass: the vertex of largest gain among those not in `D`, with its gain. -/
noncomputable def bestStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (dom D : Finset V) (st : ℕ × Option V) (v : V) : (ℕ × Option V) × ℕ :=
  (if v ∈ D then st
   else if st.2 = none ∨ st.1 < ((cn G v).filter (fun u => u ∉ dom)).card then
     (((cn G v).filter (fun u => u ∉ dom)).card, some v)
   else st,
   2 * (G.degree v + 1))

theorem bestStep_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (dom D : Finset V) (a : ℕ × Option V) (v : V) :
    (bestStep G dom D a v).2 ≤ 2 * (G.degree v + 1) := by
  unfold bestStep
  exact Nat.le_refl _

/-- A pass over the vertices. -/
noncomputable def bestPass {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (dom D : Finset V) : (ℕ × Option V) × ℕ :=
  runLoop (bestStep G dom D) (0, none) (Finset.univ : Finset V).toList

/-- A pass takes at most `2 (2 m + n)` steps. -/
theorem bestPass_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (dom D : Finset V) :
    (bestPass G dom D).2 ≤ 2 * (2 * G.edgeFinset.card + Fintype.card V) := by
  have h1 := runLoop_steps_le (bestStep G dom D) (fun v => 2 * (G.degree v + 1))
    (bestStep_le G dom D) (0, none) (Finset.univ : Finset V).toList
  have h2 := perm_sum (Finset.univ : Finset V).toList (List.Perm.refl _)
    (fun v => 2 * (G.degree v + 1))
  have h3 : ∑ v : V, 2 * (G.degree v + 1) = 2 * (2 * G.edgeFinset.card + Fintype.card V) := by
    rw [← Finset.mul_sum, sum_degree_succ]
  unfold bestPass
  omega

/-- The cost of marking the closed neighbourhood of the vertex found by a pass (none: nothing). -/
noncomputable def markCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Option V) : ℕ :=
  o.elim 0 (fun b => G.degree b + 1)

theorem markCost_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : Option V) : markCost G o ≤ Fintype.card V := by
  cases o with
  | none => simp [markCost]
  | some b =>
    have h := G.degree_lt_card_verts b
    show G.degree b + 1 ≤ Fintype.card V
    omega

/-- One residual pass: when some vertex is undominated, find the vertex of largest gain and add it
if its gain is positive. -/
noncomputable def residualStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Finset V × Finset V) (_u : Unit) : (Finset V × Finset V) × ℕ :=
  if st.2.card < Fintype.card V then
    if 0 < (bestPass G st.2 st.1).1.1 then
      ((bestPass G st.2 st.1).1.2.elim st (fun b => (insert b st.1, st.2 ∪ cn G b)),
        (bestPass G st.2 st.1).2 + markCost G (bestPass G st.2 st.1).1.2)
    else (st, (bestPass G st.2 st.1).2)
  else (st, 1)

theorem residualStep_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st : Finset V × Finset V) (u : Unit) :
    (residualStep G st u).2 ≤ 2 * (2 * G.edgeFinset.card + Fintype.card V) + Fintype.card V + 1 := by
  have h1 := bestPass_steps_le G st.2 st.1
  have h2 := markCost_le G (bestPass G st.2 st.1).1.2
  unfold residualStep
  split_ifs <;> omega

/-- The first selected seed and its marking: `{seed}` and `N[seed]`. -/
noncomputable def seedInit {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : Finset V × Finset V :=
  ({seed}, cn G seed)

/-- The pass that finds the second vertex of the seed, and the state after adding it. -/
noncomputable def seedPass {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : (ℕ × Option V) × ℕ :=
  bestPass G (seedInit G seed).2 (seedInit G seed).1

noncomputable def seedState1 {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : Finset V × Finset V :=
  if 0 < (seedPass G seed).1.1 then
    (seedPass G seed).1.2.elim (seedInit G seed)
      (fun b => (insert b (seedInit G seed).1, (seedInit G seed).2 ∪ cn G b))
  else seedInit G seed

/-- The four residual passes. -/
noncomputable def seedResid {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : (Finset V × Finset V) × ℕ :=
  runLoop (residualStep G) (seedState1 G seed) [(), (), (), ()]

/-- The completing sweep, when the set does not dominate; its outer loop over the closed degrees
costs `n`. -/
noncomputable def seedFall {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : (Finset V × Finset V) × ℕ :=
  if (seedResid G seed).1.2.card < Fintype.card V then
    runLoop (cdStep G) (seedResid G seed).1 (cdOrder G)
  else ((seedResid G seed).1, 0)

/-- The pruned set of a seed. -/
noncomputable def seedPruned {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : Finset V × ℕ :=
  prune G (seedFall G seed).1.1

/-- The steps of one seed: the marking of `N[seed]` (`n`), the pass for the second vertex, its
marking (`n`), the four residual passes, the outer loop of the sweep (`n`), the sweep, the pruning,
and the test of domination. -/
noncomputable def seedCost {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) : ℕ :=
  Fintype.card V + (seedPass G seed).2 + markCost G (seedPass G seed).1.2 +
    (seedResid G seed).2 + Fintype.card V + (seedFall G seed).2 + (seedPruned G seed).2 +
    (4 * Fintype.card V + 2 * G.edgeFinset.card)

theorem seedResid_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (seed : V) :
    (seedResid G seed).2 ≤
      4 * (2 * (2 * G.edgeFinset.card + Fintype.card V) + Fintype.card V + 1) := by
  have h := runLoop_steps_le (residualStep G)
    (fun _ => 2 * (2 * G.edgeFinset.card + Fintype.card V) + Fintype.card V + 1)
    (residualStep_le G) (seedState1 G seed) [(), (), (), ()]
  unfold seedResid
  refine h.trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- The sweep takes at most `2 (2 m + n)` steps. -/
theorem seedFall_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (seed : V) :
    (seedFall G seed).2 ≤ 2 * (2 * G.edgeFinset.card + Fintype.card V) := by
  have h1 := runLoop_steps_le (cdStep G) (fun v => 2 * (G.degree v + 1)) (cdStep_le G)
    (seedResid G seed).1 (cdOrder G)
  have h2 := perm_sum (cdOrder G) (cdOrder_perm G) (fun v => 2 * (G.degree v + 1))
  have h3 : ∑ v : V, 2 * (G.degree v + 1) = 2 * (2 * G.edgeFinset.card + Fintype.card V) := by
    rw [← Finset.mul_sum, sum_degree_succ]
  unfold seedFall
  split_ifs
  · omega
  · dsimp only
    omega

/-- One seed takes at most `27 n + 34 m + 4` steps. -/
theorem seedCost_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (seed : V) :
    seedCost G seed ≤ 27 * Fintype.card V + 34 * G.edgeFinset.card + 4 := by
  have h1 := bestPass_steps_le G (seedInit G seed).2 (seedInit G seed).1
  have h2 := markCost_le G (seedPass G seed).1.2
  have h3 := seedResid_le G seed
  have h4 := seedFall_le G seed
  have h5 := prune_steps_le G (seedFall G seed).1.1
  unfold seedCost
  unfold seedPass at h2 ⊢
  unfold seedPruned
  omega

/-- The test of domination of the pruned set of a seed. -/
noncomputable def seedDominates {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) : Bool :=
  decide (∀ v : V, v ∈ D ∨ ∃ u ∈ D, G.Adj u v)

/-- One iteration of the loop over the seeds: the state is the smallest dominating set so far and
whether the function has returned (a set of at most two vertices). -/
noncomputable def seedsStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Option (Finset V) × Bool) (seed : V) : (Option (Finset V) × Bool) × ℕ :=
  if st.2 then (st, 1)
  else if seedDominates G (seedPruned G seed).1 then
    if (seedPruned G seed).1.card ≤ 2 then ((some (seedPruned G seed).1, true), seedCost G seed + 1)
    else
      ((match st.1 with
        | none => some (seedPruned G seed).1
        | some b => if (seedPruned G seed).1.card < b.card then some (seedPruned G seed).1 else some b,
        false), seedCost G seed + 1)
  else (st, seedCost G seed + 1)

theorem seedsStep_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st : Option (Finset V) × Bool) (seed : V) :
    (seedsStep G st seed).2 ≤ 27 * Fintype.card V + 34 * G.edgeFinset.card + 5 := by
  have h := seedCost_le G seed
  unfold seedsStep
  split_ifs <;> omega

/-- The seeds: the four vertices of largest closed degree. -/
noncomputable def fourSeedsList {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : List V :=
  (cdOrder G).take 4

/-- `seed_and_complete_dominating_set` with four seeds: the buckets (`4 n`) and the loop. -/
noncomputable def fourSeeds {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V × ℕ :=
  (((runLoop (seedsStep G) (none, false) (fourSeedsList G)).1.1).getD ∅,
    4 * Fintype.card V + (runLoop (seedsStep G) (none, false) (fourSeedsList G)).2)

/-- `four_seeds` takes at most `112 n + 136 m + 20` steps. -/
theorem fourSeeds_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (fourSeeds G).2 ≤ 112 * Fintype.card V + 136 * G.edgeFinset.card + 20 := by
  have h1 := runLoop_steps_le (seedsStep G)
    (fun _ => 27 * Fintype.card V + 34 * G.edgeFinset.card + 5) (seedsStep_le G)
    (none, false) (fourSeedsList G)
  have h2 : ((fourSeedsList G).map
      (fun _ => 27 * Fintype.card V + 34 * G.edgeFinset.card + 5)).sum ≤
      4 * (27 * Fintype.card V + 34 * G.edgeFinset.card + 5) := by
    have h := List.sum_le_length_nsmul
      ((fourSeedsList G).map (fun _ => 27 * Fintype.card V + 34 * G.edgeFinset.card + 5))
      (27 * Fintype.card V + 34 * G.edgeFinset.card + 5)
      (by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨a, _, rfl⟩ := hx
        exact Nat.le_refl _)
    have hl : (fourSeedsList G).length ≤ 4 := by
      unfold fourSeedsList
      simp
    rw [List.length_map, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ hl)
  unfold fourSeeds
  dsimp only
  omega

end Vega

/-!
# `max_coverage` as a metered program

`greedy_max_coverage_dominating_set` keeps, for each vertex, its gain (the number of undominated
vertices of its closed neighbourhood) and a bucket queue keyed by gain, with lazy deletion: when a
gain drops, a fresh entry is pushed into the lower bucket, and a stale entry is discarded when popped.
The pointer `top` to the highest bucket only moves down.

Here the queue is the function `buckets : ℕ → List V`, and the program is `coverRun`, a loop of
rounds. Each round pops entries until one is current (`popNext`), selects its vertex, and for every
vertex `w` that the selection newly dominates reads `N[w]` and decrements the gain of each unselected
`z ∈ N[w]`, pushing a fresh entry when the gain stays positive.

The steps are charged one for each entry popped, one for each move of `top`, `deg s + 1` for reading
`N[s]`, and for each newly dominated `w` two for each `z ∈ N[w]` (the read and the push) and one for
the test of `w`. The bound is proved by a potential, the sum of

* `covPhi`, the number of entries in the buckets at or below `top`,
* `top`,
* `qf`, the sum of `deg v + 3` over the unselected vertices,
* `4 · pf`, four times the sum of `deg w + 1` over the undominated vertices,

which is at least the steps still to come. The initial table of gains, the maximum, the buckets and
the set of undominated vertices are charged `5 n + 1`.
-/

namespace Vega

open Finset

theorem cn_card_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (cn G v).card ≤ G.degree v + 1 := by
  unfold cn
  calc (insert v (G.neighborFinset v)).card ≤ (G.neighborFinset v).card + 1 :=
        Finset.card_insert_le _ _
    _ = G.degree v + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]

/-- The state of the queue: the buckets, the pointer, the gains, the selected and the undominated
vertices. -/
structure CovState (V : Type*) where
  buckets : ℕ → List V
  top : ℕ
  gain : V → ℕ
  sel : Finset V
  und : Finset V

/-- The entries in the buckets at or below the pointer. -/
noncomputable def covPhi {V : Type*} (st : CovState V) : ℕ :=
  ∑ i ∈ Finset.range (st.top + 1), (st.buckets i).length

/-- The sum of `deg v + 3` over the unselected vertices. -/
noncomputable def qf {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (sel : Finset V) : ℕ :=
  ∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ sel), (G.degree v + 3)

/-- The sum of `deg w + 1` over the undominated vertices. -/
noncomputable def pf {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (und : Finset V) : ℕ :=
  ∑ w ∈ und, (G.degree w + 1)

theorem covPhi_dec_top {V : Type*} (st : CovState V) (h0 : st.top ≠ 0)
    (hb : st.buckets st.top = []) :
    covPhi { st with top := st.top - 1 } = covPhi st := by
  have h1 : st.top - 1 + 1 = st.top := by omega
  unfold covPhi
  dsimp only
  rw [h1, Finset.sum_range_succ, hb]
  all_goals simp

theorem covPhi_pop {V : Type*} [DecidableEq V] (st : CovState V) (c : V) (rest : List V)
    (hb : st.buckets st.top = c :: rest) :
    covPhi { st with buckets := Function.update st.buckets st.top rest } + 1 = covPhi st := by
  have h1 : ∑ i ∈ Finset.range st.top, (Function.update st.buckets st.top rest i).length
      = ∑ i ∈ Finset.range st.top, (st.buckets i).length :=
    Finset.sum_congr rfl (fun i hi => by
      rw [Function.update_apply, ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hi))])
  unfold covPhi
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h1, Function.update_apply, ite_eq_left rfl, hb]
  all_goals (simp only [List.length_cons]; omega)

theorem covPhi_push {V : Type*} [DecidableEq V] (st st' : CovState V) (g : ℕ) (z : V)
    (ht : st'.top = st.top)
    (hb : st'.buckets = Function.update st.buckets g (z :: st.buckets g)) :
    covPhi st' ≤ covPhi st + 1 := by
  unfold covPhi
  rw [ht, hb]
  have h1 : ∀ i, (Function.update st.buckets g (z :: st.buckets g) i).length ≤
      (st.buckets i).length + (if i = g then 1 else 0) := by
    intro i
    rw [Function.update_apply]
    by_cases h : i = g
    · subst h
      simp
    · simp [h]
  have h2 : ∑ i ∈ Finset.range (st.top + 1), (if i = g then 1 else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  calc ∑ i ∈ Finset.range (st.top + 1),
        (Function.update st.buckets g (z :: st.buckets g) i).length
      ≤ ∑ i ∈ Finset.range (st.top + 1), ((st.buckets i).length + (if i = g then 1 else 0)) :=
        Finset.sum_le_sum (fun i _ => h1 i)
    _ = ∑ i ∈ Finset.range (st.top + 1), (st.buckets i).length +
        ∑ i ∈ Finset.range (st.top + 1), (if i = g then 1 else 0) := Finset.sum_add_distrib
    _ ≤ _ := by omega

/-- Popping: entries are removed from the bucket at `top` until one is current (not selected and with
gain equal to `top`); an empty bucket moves `top` down. Each popped entry and each move is one step. -/
noncomputable def popNext {V : Type*} [DecidableEq V] : ℕ → CovState V → Option V × CovState V × ℕ
  | 0, st => (none, st, 0)
  | fuel + 1, st =>
    if st.top = 0 then (none, st, 1)
    else
      match st.buckets st.top with
      | [] =>
        match popNext fuel { st with top := st.top - 1 } with
        | (o, sp, k) => (o, sp, k + 1)
      | c :: rest =>
        if c ∈ st.sel ∨ st.gain c ≠ st.top then
          match popNext fuel { st with buckets := Function.update st.buckets st.top rest } with
          | (o, sp, k) => (o, sp, k + 1)
        else (some c, { st with buckets := Function.update st.buckets st.top rest }, 1)

/-- The steps of a pop plus the entries left are at most the entries before plus the distance `top`
moved, plus one; the pointer does not rise; the selected and undominated sets are unchanged; a vertex
returned is not selected. -/
theorem popNext_spec {V : Type*} [DecidableEq V] :
    ∀ (fuel : ℕ) (st : CovState V) (o : Option V) (sp : CovState V) (k : ℕ),
      popNext fuel st = (o, sp, k) →
      sp.top ≤ st.top ∧ sp.sel = st.sel ∧ sp.und = st.und ∧ (∀ s, o = some s → s ∉ st.sel) ∧
      k + covPhi sp ≤ covPhi st + (st.top - sp.top) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st o sp k h
    simp only [popNext, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨le_refl _, rfl, rfl, ?_, ?_⟩
    · intro s hs
      cases hs
    · omega
  | succ f ih =>
    intro st o sp k h
    simp only [popNext] at h
    by_cases h0 : st.top = 0
    · rw [ite_eq_left h0] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨le_refl _, rfl, rfl, ?_, ?_⟩
      · intro s hs
        cases hs
      · omega
    · rw [ite_eq_right h0] at h
      rcases hb : st.buckets st.top with _ | ⟨c, rest⟩
      · simp only [hb] at h
        rcases hr : popNext f { st with top := st.top - 1 } with ⟨o', sp', k'⟩
        simp only [hr, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨a1, a2, a3, a4, a5⟩ := ih _ _ _ _ hr
        have a1' : sp'.top ≤ st.top - 1 := a1
        have a2' : sp'.sel = st.sel := a2
        have a3' : sp'.und = st.und := a3
        have a4' : ∀ s, o' = some s → s ∉ st.sel := a4
        have a5' : k' + covPhi sp' ≤ covPhi { st with top := st.top - 1 } +
            (st.top - 1 - sp'.top) + 1 := a5
        have hp := covPhi_dec_top st h0 hb
        refine ⟨by omega, a2', a3', a4', by omega⟩
      · simp only [hb] at h
        have hp := covPhi_pop st c rest hb
        by_cases hc : c ∈ st.sel ∨ st.gain c ≠ st.top
        · rw [ite_eq_left hc] at h
          rcases hr : popNext f { st with buckets := Function.update st.buckets st.top rest } with
            ⟨o', sp', k'⟩
          simp only [hr, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨a1, a2, a3, a4, a5⟩ := ih _ _ _ _ hr
          have a1' : sp'.top ≤ st.top := a1
          have a2' : sp'.sel = st.sel := a2
          have a3' : sp'.und = st.und := a3
          have a4' : ∀ s, o' = some s → s ∉ st.sel := a4
          have a5' : k' + covPhi sp' ≤
              covPhi { st with buckets := Function.update st.buckets st.top rest } +
              (st.top - sp'.top) + 1 := a5
          exact ⟨a1', a2', a3', a4', by omega⟩
        · rw [ite_eq_right hc] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hc' : c ∉ st.sel ∧ st.gain c = st.top := by
            push Not at hc
            exact hc
          refine ⟨le_refl _, rfl, rfl, ?_, ?_⟩
          · intro s hs
            cases hs
            exact hc'.1
          · show 1 + covPhi { st with buckets := Function.update st.buckets st.top rest } ≤
              covPhi st + (st.top - st.top) + 1
            omega

/-- One decrement of the gain of `z` after a vertex of its neighbourhood became dominated: a selected
`z` is skipped (one step); otherwise the gain drops, and a fresh entry is pushed into the lower bucket
when the gain stays positive (two steps). -/
noncomputable def decStep {V : Type*} [DecidableEq V] (st : CovState V) (z : V) : CovState V × ℕ :=
  if z ∈ st.sel then (st, 1)
  else if 1 ≤ st.gain z - 1 then
    ({ st with gain := Function.update st.gain z (st.gain z - 1),
               buckets := Function.update st.buckets (st.gain z - 1)
                 (z :: st.buckets (st.gain z - 1)) }, 2)
  else ({ st with gain := Function.update st.gain z (st.gain z - 1) }, 2)

theorem decStep_spec {V : Type*} [DecidableEq V] (st : CovState V) (z : V) (st' : CovState V)
    (a : ℕ) (h : decStep st z = (st', a)) :
    st'.top = st.top ∧ st'.sel = st.sel ∧ st'.und = st.und ∧ a ≤ 2 ∧
      covPhi st' ≤ covPhi st + 1 := by
  unfold decStep at h
  split_ifs at h with h1 h2
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, by omega, by omega⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, le_refl _, covPhi_push st _ (st.gain z - 1) z rfl rfl⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, le_refl _, Nat.le_succ_of_le (Nat.le_refl _)⟩

/-- The decrements over a list of vertices. -/
noncomputable def decLoop {V : Type*} [DecidableEq V] : List V → CovState V → CovState V × ℕ
  | [], st => (st, 0)
  | z :: zs, st =>
    match decStep st z with
    | (st', a) =>
      match decLoop zs st' with
      | (st'', b) => (st'', a + b)

theorem decLoop_spec {V : Type*} [DecidableEq V] :
    ∀ (zs : List V) (st st' : CovState V) (a : ℕ), decLoop zs st = (st', a) →
      st'.top = st.top ∧ st'.sel = st.sel ∧ st'.und = st.und ∧ a ≤ 2 * zs.length ∧
        covPhi st' ≤ covPhi st + zs.length := by
  intro zs
  induction zs with
  | nil =>
    intro st st' a h
    simp only [decLoop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, by simp, by simp⟩
  | cons z zs ih =>
    intro st st' a h
    simp only [decLoop] at h
    rcases h1 : decStep st z with ⟨s1, a1⟩
    rcases h2 : decLoop zs s1 with ⟨s2, a2⟩
    simp only [h1, h2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b1, b2, b3, b4, b5⟩ := decStep_spec st z s1 a1 h1
    obtain ⟨c1, c2, c3, c4, c5⟩ := ih s1 s2 a2 h2
    refine ⟨c1.trans b1, c2.trans b2, c3.trans b3, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      omega

theorem pf_erase {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (und : Finset V) (w : V) (hw : w ∈ und) :
    pf G (und.erase w) + (G.degree w + 1) = pf G und := by
  unfold pf
  rw [add_comm]
  exact Finset.add_sum_erase und (fun w => G.degree w + 1) hw

/-- A vertex `w` that has just become dominated: it leaves the undominated set, its closed
neighbourhood is read and each unselected vertex of it is decremented; one step for the test. -/
noncomputable def wStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : CovState V) (w : V) : CovState V × ℕ :=
  match decLoop (cn G w).toList { st with und := st.und.erase w } with
  | (st', a) => (st', a + 1)

theorem wStep_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st : CovState V) (w : V) (st' : CovState V) (a : ℕ)
    (h : wStep G st w = (st', a)) :
    st'.top = st.top ∧ st'.sel = st.sel ∧ st'.und = st.und.erase w ∧
      a ≤ 3 * (G.degree w + 1) ∧ covPhi st' ≤ covPhi st + (G.degree w + 1) := by
  unfold wStep at h
  rcases hd : decLoop (cn G w).toList { st with und := st.und.erase w } with ⟨s1, a1⟩
  simp only [hd, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨b1, b2, b3, b4, b5⟩ := decLoop_spec _ _ s1 a1 hd
  have hl : (cn G w).toList.length ≤ G.degree w + 1 := by
    rw [Finset.length_toList]
    exact cn_card_le G w
  have hphi : covPhi ({ st with und := st.und.erase w } : CovState V) = covPhi st := rfl
  refine ⟨b1, b2, b3, ?_, ?_⟩
  · omega
  · omega

/-- The vertices of `N[s]` that are still undominated. -/
noncomputable def newly {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (und : Finset V) : List V :=
  ((cn G s).filter (fun w => w ∈ und)).toList

/-- The loop over the newly dominated vertices. -/
noncomputable def wLoop {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → CovState V → CovState V × ℕ
  | [], st => (st, 0)
  | w :: ws, st =>
    match wStep G st w with
    | (st', a) =>
      match wLoop G ws st' with
      | (st'', b) => (st'', a + b)

theorem wLoop_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (ws : List V) (st st' : CovState V) (a : ℕ), wLoop G ws st = (st', a) → ws.Nodup →
      (∀ w ∈ ws, w ∈ st.und) →
      st'.top = st.top ∧ st'.sel = st.sel ∧
        a ≤ 3 * (ws.map (fun w => G.degree w + 1)).sum ∧
        covPhi st' ≤ covPhi st + (ws.map (fun w => G.degree w + 1)).sum ∧
        pf G st'.und + (ws.map (fun w => G.degree w + 1)).sum ≤ pf G st.und := by
  intro ws
  induction ws with
  | nil =>
    intro st st' a h _ _
    simp only [wLoop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, by simp, by simp, by simp⟩
  | cons w ws ih =>
    intro st st' a h hnd hsub
    simp only [wLoop] at h
    rcases h1 : wStep G st w with ⟨s1, a1⟩
    rcases h2 : wLoop G ws s1 with ⟨s2, a2⟩
    simp only [h1, h2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hw : w ∈ st.und := hsub w (by simp)
    obtain ⟨b1, b2, b3, b4, b5⟩ := wStep_spec G st w s1 a1 h1
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ ws, x ∈ s1.und := by
      intro x hx
      rw [b3]
      exact Finset.mem_erase.mpr ⟨fun hxw => hnd'.1 (hxw ▸ hx), hsub x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := ih s1 s2 a2 h2 hnd'.2 hsub'
    have hp := pf_erase G st.und w hw
    rw [b3] at c5
    simp only [List.map_cons, List.sum_cons]
    refine ⟨c1.trans b1, c2.trans b2, by omega, by omega, by omega⟩

/-- Selecting `s`: `N[s]` is read (`deg s + 1`), `s` is marked selected, and each newly dominated
vertex is processed. -/
noncomputable def selectVertex {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) (sp : CovState V) : CovState V × ℕ :=
  match wLoop G (newly G s sp.und) { sp with sel := insert s sp.sel } with
  | (st', a) => (st', a + (G.degree s + 1))

theorem selectVertex_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) (sp st' : CovState V) (a : ℕ)
    (h : selectVertex G s sp = (st', a)) :
    st'.top = sp.top ∧ st'.sel = insert s sp.sel ∧
      a + 4 * pf G st'.und + covPhi st' ≤ 4 * pf G sp.und + covPhi sp + (G.degree s + 1) := by
  unfold selectVertex at h
  rcases hw : wLoop G (newly G s sp.und) { sp with sel := insert s sp.sel } with ⟨s1, a1⟩
  simp only [hw, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hnd : (newly G s sp.und).Nodup := Finset.nodup_toList _
  have hsub : ∀ w ∈ newly G s sp.und,
      w ∈ ({ sp with sel := insert s sp.sel } : CovState V).und := by
    intro w hw'
    unfold newly at hw'
    rw [Finset.mem_toList, Finset.mem_filter] at hw'
    exact hw'.2
  obtain ⟨b1, b2, b3, b4, b5⟩ := wLoop_spec G _ _ s1 a1 hw hnd hsub
  have hphi : covPhi ({ sp with sel := insert s sp.sel } : CovState V) = covPhi sp := rfl
  have hpf : pf G ({ sp with sel := insert s sp.sel } : CovState V).und = pf G sp.und := rfl
  refine ⟨b1, b2, ?_⟩
  omega

/-- The loop of rounds, with fuel. -/
noncomputable def coverRun {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → CovState V → Finset V × ℕ
  | 0, st => (st.sel, 0)
  | f + 1, st =>
    if st.und = ∅ then (st.sel, 1)
    else
      match popNext (covPhi st + st.top + 1) st with
      | (none, sp, k) => (sp.sel, k + 1)
      | (some s, sp, k) =>
        match selectVertex G s sp with
        | (st', a) =>
          match coverRun G f st' with
          | (D, b) => (D, b + k + a + 1)

/-- Selecting an unselected vertex lowers `qf` by `deg s + 3`. -/
theorem qf_step {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (sel : Finset V) (s : V) (hs : s ∉ sel) :
    qf G (insert s sel) + (G.degree s + 3) ≤ qf G sel := by
  have h1 : insert s ((Finset.univ : Finset V).filter (fun v => v ∉ insert s sel)) ⊆
      (Finset.univ : Finset V).filter (fun v => v ∉ sel) := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hx with hx | hx
    · rw [hx]
      exact hs
    · exact fun h => (Finset.mem_filter.mp hx).2 (Finset.mem_insert_of_mem h)
  have h2 : s ∉ (Finset.univ : Finset V).filter (fun v => v ∉ insert s sel) := by
    intro h
    exact (Finset.mem_filter.mp h).2 (Finset.mem_insert_self _ _)
  have h3 := Finset.sum_le_sum_of_subset (f := fun v => G.degree v + 3) h1
  rw [Finset.sum_insert h2] at h3
  unfold qf
  omega

/-- The rounds take at most `covPhi + top + qf + 4 pf + 2` steps. -/
theorem coverRun_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (f : ℕ) (st : CovState V) (D : Finset V) (b : ℕ), coverRun G f st = (D, b) →
      b ≤ covPhi st + st.top + qf G st.sel + 4 * pf G st.und + 2 := by
  intro f
  induction f with
  | zero =>
    intro st D b h
    simp only [coverRun, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    omega
  | succ f ih =>
    intro st D b h
    simp only [coverRun] at h
    by_cases hu : st.und = ∅
    · rw [ite_eq_left hu] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      omega
    · rw [ite_eq_right hu] at h
      rcases hp : popNext (covPhi st + st.top + 1) st with ⟨o, sp, k⟩
      cases o with
      | none =>
        simp only [hp, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        obtain ⟨hsp_top, hsp_sel, hsp_und, _, hpop⟩ := popNext_spec _ _ _ _ _ hp
        have hqf : qf G sp.sel = qf G st.sel := by rw [hsp_sel]
        have hpf : pf G sp.und = pf G st.und := by rw [hsp_und]
        omega
      | some s =>
        simp only [hp] at h
        rcases hs : selectVertex G s sp with ⟨st', a⟩
        rcases hr : coverRun G f st' with ⟨D', b'⟩
        simp only [hs, hr, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        obtain ⟨hsp_top, hsp_sel, hsp_und, hs_not_sel, hpop⟩ := popNext_spec _ _ _ _ _ hp
        -- KEY FIX (1): also extract the `und` field of `selectVertex_spec`.
        -- If your spec has a different name/order, adjust here.
        obtain ⟨hst_top, hst_sel, hsel_pot, hst_und⟩ := selectVertex_spec G s sp st' a hs
        have hih := ih st' D' b' hr
        have hs_not_sel' : s ∉ sp.sel := by rwa [hsp_sel]
        have hqf := qf_step G sp.sel s hs_not_sel'
        have hqf_eq : qf G st'.sel = qf G (insert s sp.sel) := by rw [hst_sel]
        have hpf_eq : pf G sp.und = pf G st.und := by rw [hsp_und]
        -- KEY FIX (2): relate `pf G st'.und` to `pf G st.und` via the `und` field.
        have hpf_eq' : pf G st'.und = pf G st.und := by rw [hst_und, hpf_eq]
        omega
        
/-- The largest initial gain. -/
noncomputable def maxGain {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ : Finset V).sup (fun v => G.degree v + 1)

/-- The initial state: gain `deg v + 1`, each vertex in the bucket of its gain, nothing selected,
everything undominated. -/
noncomputable def covInit {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : CovState V where
  buckets := fun g => (Finset.univ : Finset V).toList.filter (fun v => decide (G.degree v + 1 = g))
  top := maxGain G
  gain := fun v => G.degree v + 1
  sel := ∅
  und := Finset.univ

theorem sum_fiber_le {V : Type*} (f : V → ℕ) (s : ℕ) :
    ∀ l : List V, ∑ g ∈ Finset.range s, (l.filter (fun v => decide (f v = g))).length ≤ l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    have h : ∀ g, ((a :: t).filter (fun v => decide (f v = g))).length =
        (t.filter (fun v => decide (f v = g))).length + (if f a = g then 1 else 0) := by
      intro g
      by_cases hg : f a = g
      · simp [hg]
      · simp [hg]
    simp only [h, Finset.sum_add_distrib, List.length_cons]
    have h2 : ∑ g ∈ Finset.range s, (if f a = g then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq]
      split_ifs <;> omega
    omega

theorem maxGain_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : maxGain G ≤ Fintype.card V := by
  unfold maxGain
  refine Finset.sup_le (fun v _ => ?_)
  have := G.degree_lt_card_verts v
  show G.degree v + 1 ≤ Fintype.card V
  omega

theorem covInit_phi_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : covPhi (covInit G) ≤ Fintype.card V := by
  have h := sum_fiber_le (fun v => G.degree v + 1) ((covInit G).top + 1)
    (Finset.univ : Finset V).toList
  rw [Finset.length_toList, Finset.card_univ] at h
  exact h

theorem covInit_qf_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    qf G (covInit G).sel ≤ 2 * G.edgeFinset.card + 3 * Fintype.card V := by
  have hf : (Finset.univ : Finset V).filter (fun v => v ∉ (covInit G).sel) = Finset.univ := by
    ext x
    simp [covInit]
  have hs : ∑ v : V, (G.degree v + 3) = (∑ v : V, (G.degree v + 1)) + ∑ v : V, 2 := by
    rw [← Finset.sum_add_distrib]
  unfold qf
  rw [hf, hs, sum_degree_succ, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

/-- `greedy_max_coverage_dominating_set`: the initial tables (`5 n + 1`), the rounds, and the
pruning. -/
noncomputable def maxCoverage {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V × ℕ :=
  match coverRun G (Fintype.card V + 1) (covInit G) with
  | (D, b) => ((prune G D).1, 5 * Fintype.card V + 1 + b + (prune G D).2)

/-- `max_coverage` takes at most `18 n + 18 m + 3` steps. -/
theorem maxCoverage_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (maxCoverage G).2 ≤ 18 * Fintype.card V + 18 * G.edgeFinset.card + 3 := by
  unfold maxCoverage
  rcases hr : coverRun G (Fintype.card V + 1) (covInit G) with ⟨D, b⟩
  simp only
  have h1 := coverRun_steps_le G _ _ D b hr
  have h2 := prune_steps_le G D
  have h3 := covInit_phi_le G
  have h4 := maxGain_le G
  have h5 := covInit_qf_le G
  have h6 : pf G (covInit G).und = 2 * G.edgeFinset.card + Fintype.card V := by
    unfold pf
    exact sum_degree_succ G
  have h7 : (covInit G).top = maxGain G := rfl
  omega

end Vega

/-!
# `union_reprune` as a metered program

`union_reprune` counts the votes of the candidate sets, takes the vertices with at least half of the
votes as seeds, completes them into a dominating set with `_complete`, and prunes.

`_complete` first selects each seed (it reads `N[seed]` and, for each undominated `y` there, marks `y`
dominated and decrements the gain of every vertex of `N[y]`). It then builds a bucket queue from the
gains and repeats: pop an entry; if its gain differs from the bucket's level, move the entry to the
bucket of its gain (dropping it when the gain is `0`); otherwise select the vertex.

A vertex has at most one entry. The queue is therefore the function `lvl : V → ℕ`, the bucket of the
entry of each vertex (`0` for none); which vertex of the top bucket is popped is left to the program
(the first one of a list) and the bound holds for every choice. The gain of an entry never exceeds
its level, so a stale pop strictly lowers the level of one vertex, and a selection removes the
entry. The potential is `∑ lvl`, plus `top`, plus `qq` (the sum of `deg v + 3` over the vertices with
an entry), plus `2 · pf`.
-/

namespace Vega

open Finset

structure CS (V : Type*) where
  lvl : V → ℕ
  top : ℕ
  gain : V → ℕ
  chosen : Finset V
  und : Finset V

/-- The sum of the levels. -/
noncomputable def psi {V : Type*} [Fintype V] (lvl : V → ℕ) : ℕ := ∑ v, lvl v

/-- The sum of `deg v + 3` over the vertices that have an entry. -/
noncomputable def qq {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lvl : V → ℕ) : ℕ :=
  ∑ v, (if 1 ≤ lvl v then G.degree v + 3 else 0)

/-- The gain of an entry does not exceed its level. -/
noncomputable def InvC {V : Type*} (st : CS V) : Prop := ∀ v, 1 ≤ st.lvl v → st.gain v ≤ st.lvl v

theorem sum_update_point {V : Type*} [DecidableEq V] [Fintype V] (F : V → ℕ → ℕ) (lvl : V → ℕ)
    (c : V) (x : ℕ) :
    ∑ v, F v (Function.update lvl c x v) + F c (lvl c) = ∑ v, F v (lvl v) + F c x := by
  have h1 : F c (Function.update lvl c x c) +
      ∑ v ∈ (Finset.univ : Finset V).erase c, F v (Function.update lvl c x v) =
      ∑ v, F v (Function.update lvl c x v) :=
    Finset.add_sum_erase (Finset.univ : Finset V) (fun v => F v (Function.update lvl c x v))
      (Finset.mem_univ c)
  have h2 : F c (lvl c) + ∑ v ∈ (Finset.univ : Finset V).erase c, F v (lvl v) =
      ∑ v, F v (lvl v) :=
    Finset.add_sum_erase (Finset.univ : Finset V) (fun v => F v (lvl v)) (Finset.mem_univ c)
  have h3 : ∑ v ∈ (Finset.univ : Finset V).erase c, F v (Function.update lvl c x v) =
      ∑ v ∈ (Finset.univ : Finset V).erase c, F v (lvl v) :=
    Finset.sum_congr rfl (fun v hv => by
      rw [Function.update_apply, ite_eq_right (Finset.ne_of_mem_erase hv)])
  have h4 : F c (Function.update lvl c x c) = F c x := by
    rw [Function.update_apply, ite_eq_left rfl]
  omega

theorem invC_update {V : Type*} [DecidableEq V] (st : CS V) (hinv : InvC st) (c : V) (x : ℕ)
    (hx : 1 ≤ x → st.gain c ≤ x) :
    InvC ({ st with lvl := Function.update st.lvl c x } : CS V) := by
  intro v hv
  change 1 ≤ Function.update st.lvl c x v at hv
  change st.gain v ≤ Function.update st.lvl c x v
  by_cases hvc : v = c
  · subst hvc
    rw [Function.update_apply, ite_eq_left rfl] at hv ⊢
    exact hx hv
  · rw [Function.update_apply, ite_eq_right hvc] at hv ⊢
    exact hinv v hv

theorem invC_mono {V : Type*} (st st' : CS V) (hinv : InvC st) (hl : st'.lvl = st.lvl)
    (hg : ∀ v, st'.gain v ≤ st.gain v) : InvC st' := by
  intro v hv
  rw [hl] at hv ⊢
  exact le_trans (hg v) (hinv v hv)

/-- The first vertex of the top bucket, if there is one. -/
noncomputable def bucketHead {V : Type*} [DecidableEq V] [Fintype V] (st : CS V) : Option V :=
  ((Finset.univ : Finset V).filter (fun v => st.lvl v = st.top)).toList.head?

theorem bucketHead_spec {V : Type*} [DecidableEq V] [Fintype V] (st : CS V) (c : V)
    (h : bucketHead st = some c) : st.lvl c = st.top := by
  unfold bucketHead at h
  have h1 := List.mem_of_mem_head? h
  rw [Finset.mem_toList, Finset.mem_filter] at h1
  exact h1.2

/-- Popping: one step for each iteration of the loop of the Python. An empty top bucket moves `top`
down; a stale entry moves to the bucket of its gain; a current entry is returned. -/
noncomputable def popC {V : Type*} [DecidableEq V] [Fintype V] : ℕ → CS V → Option V × CS V × ℕ
  | 0, st => (none, st, 0)
  | fuel + 1, st =>
    if st.top = 0 then (none, st, 1)
    else
      match bucketHead st with
      | none =>
        match popC fuel { st with top := st.top - 1 } with
        | (o, sp, k) => (o, sp, k + 1)
      | some c =>
        if st.gain c ≠ st.top then
          match popC fuel { st with lvl := Function.update st.lvl c (st.gain c) } with
          | (o, sp, k) => (o, sp, k + 1)
        else (some c, { st with lvl := Function.update st.lvl c 0 }, 1)

theorem popC_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (fuel : ℕ) (st : CS V) (o : Option V) (sp : CS V) (k : ℕ), InvC st →
      popC fuel st = (o, sp, k) →
      sp.top ≤ st.top ∧ sp.gain = st.gain ∧ sp.und = st.und ∧ InvC sp ∧
      (∀ s, o = some s → qq G sp.lvl + (G.degree s + 3) ≤ qq G st.lvl) ∧
      qq G sp.lvl ≤ qq G st.lvl ∧
      k + psi sp.lvl ≤ psi st.lvl + (st.top - sp.top) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st o sp k hinv h
    simp only [popC, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨le_refl _, rfl, rfl, hinv, ?_, le_refl _, ?_⟩
    · intro s hs
      cases hs
    · omega
  | succ f ih =>
    intro st o sp k hinv h
    simp only [popC] at h
    by_cases h0 : st.top = 0
    · rw [ite_eq_left h0] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨le_refl _, rfl, rfl, hinv, ?_, le_refl _, ?_⟩
      · intro s hs
        cases hs
      · omega
    · rw [ite_eq_right h0] at h
      rcases hb : bucketHead st with _ | c
      · simp only [hb] at h
        rcases hr : popC f { st with top := st.top - 1 } with ⟨o', sp', k'⟩
        simp only [hr, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hinv' : InvC ({ st with top := st.top - 1 } : CS V) := fun v hv => hinv v hv
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih _ _ _ _ hinv' hr
        have a1' : sp'.top ≤ st.top - 1 := a1
        have a2' : sp'.gain = st.gain := a2
        have a3' : sp'.und = st.und := a3
        have a5' : ∀ s, o' = some s → qq G sp'.lvl + (G.degree s + 3) ≤ qq G st.lvl := a5
        have a6' : qq G sp'.lvl ≤ qq G st.lvl := a6
        have a7' : k' + psi sp'.lvl ≤ psi st.lvl + (st.top - 1 - sp'.top) + 1 := a7
        exact ⟨by omega, a2', a3', a4, a5', a6', by omega⟩
      · simp only [hb] at h
        have hl := bucketHead_spec st c hb
        have h1 : 1 ≤ st.lvl c := by
          rw [hl]
          omega
        have hps : psi (Function.update st.lvl c (st.gain c)) + st.lvl c =
            psi st.lvl + st.gain c :=
          sum_update_point (fun _ l => l) st.lvl c (st.gain c)
        have hqq : qq G (Function.update st.lvl c (st.gain c)) +
            (if 1 ≤ st.lvl c then G.degree c + 3 else 0) =
            qq G st.lvl + (if 1 ≤ st.gain c then G.degree c + 3 else 0) :=
          sum_update_point (fun v l => if 1 ≤ l then G.degree v + 3 else 0) st.lvl c (st.gain c)
        by_cases hs : st.gain c ≠ st.top
        · rw [ite_eq_left hs] at h
          rcases hr : popC f { st with lvl := Function.update st.lvl c (st.gain c) } with
            ⟨o', sp', k'⟩
          simp only [hr, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hinv2 : InvC ({ st with lvl := Function.update st.lvl c (st.gain c) } : CS V) :=
            invC_update st hinv c (st.gain c) (fun _ => le_refl _)
          obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih _ _ _ _ hinv2 hr
          have a1' : sp'.top ≤ st.top := a1
          have a2' : sp'.gain = st.gain := a2
          have a3' : sp'.und = st.und := a3
          have a5' : ∀ s, o' = some s →
              qq G sp'.lvl + (G.degree s + 3) ≤ qq G (Function.update st.lvl c (st.gain c)) := a5
          have a6' : qq G sp'.lvl ≤ qq G (Function.update st.lvl c (st.gain c)) := a6
          have a7' : k' + psi sp'.lvl ≤ psi (Function.update st.lvl c (st.gain c)) +
              (st.top - sp'.top) + 1 := a7
          have hlt : st.gain c < st.top := by
            have := hinv c h1
            rw [hl] at this
            omega
          have hqle : (if 1 ≤ st.gain c then G.degree c + 3 else 0) ≤ G.degree c + 3 := by
            split_ifs <;> omega
          rw [ite_eq_left h1] at hqq
          have hqd : qq G (Function.update st.lvl c (st.gain c)) ≤ qq G st.lvl := by omega
          exact ⟨a1', a2', a3', a4, fun s hs' => by have := a5' s hs'; omega,
            by omega, by omega⟩
        · rw [ite_eq_right hs] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hs' : st.gain c = st.top := by
            by_contra hne
            exact hs hne
          have hinv2 : InvC ({ st with lvl := Function.update st.lvl c 0 } : CS V) :=
            invC_update st hinv c 0 (fun h => absurd h (by omega))
          have hps0 : psi (Function.update st.lvl c 0) + st.lvl c = psi st.lvl + 0 :=
            sum_update_point (fun _ l => l) st.lvl c 0
          have hqq0 : qq G (Function.update st.lvl c 0) +
              (if 1 ≤ st.lvl c then G.degree c + 3 else 0) =
              qq G st.lvl + (if 1 ≤ 0 then G.degree c + 3 else 0) :=
            sum_update_point (fun v l => if 1 ≤ l then G.degree v + 3 else 0) st.lvl c 0
          rw [ite_eq_left h1, ite_eq_right (show ¬ (1 ≤ 0) by omega)] at hqq0
          refine ⟨le_refl _, rfl, rfl, hinv2, ?_, ?_, ?_⟩
          · intro s hs2
            have hcs : c = s := Option.some.inj hs2
            rw [← hcs]
            show qq G (Function.update st.lvl c 0) + (G.degree c + 3) ≤ qq G st.lvl
            omega
          · show qq G (Function.update st.lvl c 0) ≤ qq G st.lvl
            omega
          · show 1 + psi (Function.update st.lvl c 0) ≤ psi st.lvl + (st.top - st.top) + 1
            omega

/-- The gain of `z` drops by one (one step). -/
noncomputable def decLoopC {V : Type*} [DecidableEq V] : List V → CS V → CS V × ℕ
  | [], st => (st, 0)
  | z :: zs, st =>
    match decLoopC zs { st with gain := Function.update st.gain z (st.gain z - 1) } with
    | (st', a) => (st', a + 1)

theorem decLoopC_spec {V : Type*} [DecidableEq V] :
    ∀ (zs : List V) (st st' : CS V) (a : ℕ), decLoopC zs st = (st', a) →
      st'.lvl = st.lvl ∧ st'.top = st.top ∧ st'.und = st.und ∧
        (∀ v, st'.gain v ≤ st.gain v) ∧ a = zs.length := by
  intro zs
  induction zs with
  | nil =>
    intro st st' a h
    simp only [decLoopC, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun v => le_refl _, by simp⟩
  | cons z zs ih =>
    intro st st' a h
    simp only [decLoopC] at h
    rcases hr : decLoopC zs { st with gain := Function.update st.gain z (st.gain z - 1) } with
      ⟨s1, a1⟩
    simp only [hr, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b1, b2, b3, b4, b5⟩ := ih _ s1 a1 hr
    refine ⟨b1, b2, b3, ?_, ?_⟩
    · intro v
      have h1 := b4 v
      have h2 : Function.update st.gain z (st.gain z - 1) v ≤ st.gain v := by
        rw [Function.update_apply]
        split_ifs with h
        · subst h
          omega
        · exact le_refl _
      exact le_trans h1 h2
    · simp only [List.length_cons]
      omega

/-- A newly dominated vertex `w`: it leaves the undominated set; its closed neighbourhood is read
(`deg w + 1`) and the gain of each vertex of it drops. -/
noncomputable def wStepC {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : CS V) (w : V) : CS V × ℕ :=
  match decLoopC (cn G w).toList { st with und := st.und.erase w } with
  | (st', a) => (st', a + (G.degree w + 1))

theorem wStepC_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st st' : CS V) (w : V) (a : ℕ) (h : wStepC G st w = (st', a)) :
    st'.lvl = st.lvl ∧ st'.top = st.top ∧ st'.und = st.und.erase w ∧
      (∀ v, st'.gain v ≤ st.gain v) ∧ a ≤ 2 * (G.degree w + 1) := by
  unfold wStepC at h
  rcases hd : decLoopC (cn G w).toList { st with und := st.und.erase w } with ⟨s1, a1⟩
  simp only [hd, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨b1, b2, b3, b4, b5⟩ := decLoopC_spec _ _ s1 a1 hd
  have hl : (cn G w).toList.length ≤ G.degree w + 1 := by
    rw [Finset.length_toList]
    exact cn_card_le G w
  refine ⟨b1, b2, b3, b4, ?_⟩
  omega

noncomputable def wLoopC {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → CS V → CS V × ℕ
  | [], st => (st, 0)
  | w :: ws, st =>
    match wStepC G st w with
    | (st', a) =>
      match wLoopC G ws st' with
      | (st'', b) => (st'', a + b)

theorem wLoopC_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (ws : List V) (st st' : CS V) (a : ℕ), wLoopC G ws st = (st', a) → ws.Nodup →
      (∀ w ∈ ws, w ∈ st.und) →
      st'.lvl = st.lvl ∧ st'.top = st.top ∧ (∀ v, st'.gain v ≤ st.gain v) ∧
        a ≤ 2 * (ws.map (fun w => G.degree w + 1)).sum ∧
        pf G st'.und + (ws.map (fun w => G.degree w + 1)).sum ≤ pf G st.und := by
  intro ws
  induction ws with
  | nil =>
    intro st st' a h _ _
    simp only [wLoopC, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, fun v => le_refl _, by simp, by simp⟩
  | cons w ws ih =>
    intro st st' a h hnd hsub
    simp only [wLoopC] at h
    rcases h1 : wStepC G st w with ⟨s1, a1⟩
    rcases h2 : wLoopC G ws s1 with ⟨s2, a2⟩
    simp only [h1, h2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hw : w ∈ st.und := hsub w (by simp)
    obtain ⟨b1, b2, b3, b4, b5⟩ := wStepC_spec G st s1 w a1 h1
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ ws, x ∈ s1.und := by
      intro x hx
      rw [b3]
      exact Finset.mem_erase.mpr ⟨fun hxw => hnd'.1 (hxw ▸ hx), hsub x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := ih s1 s2 a2 h2 hnd'.2 hsub'
    have hp := pf_erase G st.und w hw
    rw [b3] at c5
    simp only [List.map_cons, List.sum_cons]
    refine ⟨c1.trans b1, c2.trans b2, fun v => le_trans (c3 v) (b4 v), by omega, by omega⟩

/-- Selecting `s` (a seed or a popped vertex): it joins the chosen set, `N[s]` is read, and each
undominated vertex of it is processed. -/
noncomputable def selectC {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (sp : CS V) : CS V × ℕ :=
  match wLoopC G (newly G s sp.und) { sp with chosen := insert s sp.chosen } with
  | (st', a) => (st', a + (G.degree s + 1))

theorem selectC_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) (sp st' : CS V) (a : ℕ) (h : selectC G s sp = (st', a)) :
    st'.lvl = sp.lvl ∧ st'.top = sp.top ∧ (∀ v, st'.gain v ≤ sp.gain v) ∧
      a + 2 * pf G st'.und ≤ 2 * pf G sp.und + (G.degree s + 1) := by
  unfold selectC at h
  rcases hw : wLoopC G (newly G s sp.und) { sp with chosen := insert s sp.chosen } with ⟨s1, a1⟩
  simp only [hw, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hnd : (newly G s sp.und).Nodup := Finset.nodup_toList _
  have hsub : ∀ w ∈ newly G s sp.und,
      w ∈ ({ sp with chosen := insert s sp.chosen } : CS V).und := by
    intro w hw'
    unfold newly at hw'
    rw [Finset.mem_toList, Finset.mem_filter] at hw'
    exact hw'.2
  obtain ⟨b1, b2, b3, b4, b5⟩ := wLoopC_spec G _ _ s1 a1 hw hnd hsub
  have hpf : pf G ({ sp with chosen := insert s sp.chosen } : CS V).und = pf G sp.und := rfl
  refine ⟨b1, b2, b3, ?_⟩
  omega

/-- The seeds, one after the other. -/
noncomputable def seedLoop {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → CS V → CS V × ℕ
  | [], st => (st, 0)
  | s :: ss, st =>
    match selectC G s st with
    | (st', a) =>
      match seedLoop G ss st' with
      | (st'', b) => (st'', a + b)

theorem seedLoop_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (ss : List V) (st st' : CS V) (a : ℕ), seedLoop G ss st = (st', a) →
      st'.lvl = st.lvl ∧ st'.top = st.top ∧ (∀ v, st'.gain v ≤ st.gain v) ∧
        a + 2 * pf G st'.und ≤ 2 * pf G st.und + (ss.map (fun v => G.degree v + 1)).sum := by
  intro ss
  induction ss with
  | nil =>
    intro st st' a h
    simp only [seedLoop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, fun v => le_refl _, by simp⟩
  | cons s ss ih =>
    intro st st' a h
    simp only [seedLoop] at h
    rcases h1 : selectC G s st with ⟨s1, a1⟩
    rcases h2 : seedLoop G ss s1 with ⟨s2, a2⟩
    simp only [h1, h2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b1, b2, b3, b4⟩ := selectC_spec G s st s1 a1 h1
    obtain ⟨c1, c2, c3, c4⟩ := ih s1 s2 a2 h2
    simp only [List.map_cons, List.sum_cons]
    refine ⟨c1.trans b1, c2.trans b2, fun v => le_trans (c3 v) (b3 v), by omega⟩

/-- The rounds of the queue, with fuel. -/
noncomputable def complRun {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → CS V → Finset V × ℕ
  | 0, st => (st.chosen, 0)
  | f + 1, st =>
    if st.und = ∅ then (st.chosen, 1)
    else
      match popC (psi st.lvl + st.top + 1) st with
      | (none, sp, k) => (sp.chosen, k + 1)
      | (some s, sp, k) =>
        match selectC G s sp with
        | (st', a) =>
          match complRun G f st', st' with
          | (D, b), _ => (D, b + k + a + 1)

/-- The rounds take at most `∑ lvl + top + qq + 2 pf + 2` steps. -/
theorem complRun_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (f : ℕ) (st : CS V) (D : Finset V) (b : ℕ), InvC st → complRun G f st = (D, b) →
      b ≤ psi st.lvl + st.top + qq G st.lvl + 2 * pf G st.und + 2 := by
  intro f
  induction f with
  | zero =>
    intro st D b _ h
    simp only [complRun, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    omega
  | succ f ih =>
    intro st D b hinv h
    simp only [complRun] at h
    by_cases hu : st.und = ∅
    · rw [ite_eq_left hu] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      omega
    · rw [ite_eq_right hu] at h
      rcases hp : popC (psi st.lvl + st.top + 1) st with ⟨o, sp, k⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := popC_spec G _ st o sp k hinv hp
      rw [hp] at h
      cases o with
      | none =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        omega
      | some s =>
        rcases hs : selectC G s sp with ⟨st', a⟩
        rcases hr : complRun G f st' with ⟨D', b'⟩
        simp only [hs, hr, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        obtain ⟨c1, c2, c3, c4⟩ := selectC_spec G s sp st' a hs
        have hinv' : InvC st' := invC_mono sp st' a4 c1 c3
        have ih' := ih st' D' b' hinv' hr
        have hq := a5 s rfl
        have hpsi : psi st'.lvl = psi sp.lvl := by rw [c1]
        have hqq : qq G st'.lvl = qq G sp.lvl := by rw [c1]
        have hpu : pf G sp.und = pf G st.und := by rw [a3]
        rw [c2, hpsi, hqq] at ih'
        omega

/-- The initial state of `_complete`: gains `deg v + 1`, nothing chosen, everything undominated. -/
noncomputable def csInit {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    CS V where
  lvl := fun _ => 0
  top := 0
  gain := fun v => G.degree v + 1
  chosen := ∅
  und := Finset.univ

/-- After the seeds, the queue is built from the gains. -/
noncomputable def toQueue {V : Type*} [DecidableEq V] [Fintype V] (st : CS V) : CS V :=
  { st with lvl := st.gain, top := (Finset.univ : Finset V).sup st.gain }

/-- The votes of a vertex. -/
noncomputable def votes {V : Type*} [DecidableEq V] (cands : List (Finset V)) (v : V) : ℕ :=
  (cands.filter (fun c => v ∈ c)).length

/-- The seeds: the vertices with at least half of the votes. -/
noncomputable def seedList {V : Type*} [DecidableEq V] [Fintype V] (cands : List (Finset V)) : List V :=
  ((Finset.univ : Finset V).filter (fun v => (cands.length + 1) / 2 ≤ votes cands v)).toList

/-- `_complete`: the table of gains (`n`), the seeds, the buckets (`n + top + 1`), and the rounds. -/
noncomputable def completeSeeds {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seeds : List V) : Finset V × ℕ :=
  match seedLoop G seeds (csInit G) with
  | (st1, a1) =>
    match complRun G (Fintype.card V + 1) (toQueue st1), toQueue st1 with
    | (D, b), _ => (D, Fintype.card V + a1 + (Fintype.card V + (toQueue st1).top + 1) + b)

/-- `union_reprune`: the votes (`∑ |c| + n`), `_complete`, and the pruning. -/
noncomputable def unionReprune {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cands : List (Finset V)) : Finset V × ℕ :=
  ((prune G (completeSeeds G (seedList cands)).1).1,
    (cands.map Finset.card).sum + Fintype.card V + (completeSeeds G (seedList cands)).2 +
      (prune G (completeSeeds G (seedList cands)).1).2)

theorem seeds_sum_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (seeds : List V) (hnd : seeds.Nodup) :
    (seeds.map (fun v => G.degree v + 1)).sum ≤ 2 * G.edgeFinset.card + Fintype.card V := by
  have h := List.sum_toFinset (fun v => G.degree v + 1) hnd
  rw [← h]
  exact sum_closed_le G seeds.toFinset

/-- `_complete` takes at most `11 n + 10 m + 3` steps. -/
theorem completeSeeds_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (seeds : List V) (hnd : seeds.Nodup) (D : Finset V) (c : ℕ)
    (h : completeSeeds G seeds = (D, c)) :
    c ≤ 11 * Fintype.card V + 10 * G.edgeFinset.card + 3 := by
  unfold completeSeeds at h
  rcases h1 : seedLoop G seeds (csInit G) with ⟨st1, a1⟩
  rcases h2 : complRun G (Fintype.card V + 1) (toQueue st1) with ⟨D', b⟩
  simp only [h1, h2, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨s1, s2, s3, s4⟩ := seedLoop_spec G seeds (csInit G) st1 a1 h1
  have hsd := sum_degree_succ G
  have hpf0 : pf G (csInit G).und = 2 * G.edgeFinset.card + Fintype.card V := by
    show pf G Finset.univ = _
    unfold pf
    exact hsd
  have hS := seeds_sum_le G seeds hnd
  have hpf1 : pf G st1.und ≤ 2 * G.edgeFinset.card + Fintype.card V := by
    have h' := Finset.sum_le_sum_of_subset (f := fun w => G.degree w + 1)
      (Finset.subset_univ st1.und)
    unfold pf
    omega
  have hgb : ∀ v, st1.gain v ≤ G.degree v + 1 := fun v => s3 v
  have hinvq : InvC (toQueue st1) := fun v _ => le_refl _
  have hb := complRun_steps_le G _ (toQueue st1) D' b hinvq h2
  have hpsi : psi (toQueue st1).lvl ≤ 2 * G.edgeFinset.card + Fintype.card V := by
    show ∑ v, st1.gain v ≤ _
    have h' := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hgb v)
    omega
  have hqq : qq G (toQueue st1).lvl ≤ 2 * G.edgeFinset.card + 3 * Fintype.card V := by
    show ∑ v, (if 1 ≤ st1.gain v then G.degree v + 3 else 0) ≤ _
    have e : ∑ v : V, (G.degree v + 3) = (∑ v : V, (G.degree v + 1)) + ∑ v : V, 2 := by
      rw [← Finset.sum_add_distrib]
    have h' : ∑ v : V, (if 1 ≤ st1.gain v then G.degree v + 3 else 0) ≤
        ∑ v : V, (G.degree v + 3) :=
      Finset.sum_le_sum (fun v _ => by split_ifs <;> omega)
    rw [e, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h'
    omega
  have htop : (toQueue st1).top ≤ Fintype.card V := by
    show (Finset.univ : Finset V).sup st1.gain ≤ _
    refine Finset.sup_le (fun v _ => ?_)
    have h3 := G.degree_lt_card_verts v
    have h4 := hgb v
    omega
  have hpfq : pf G (toQueue st1).und = pf G st1.und := rfl
  omega

/-- `union_reprune` takes at most `(s + 16) n + 18 m + 3` steps for `s` candidates. -/
theorem unionReprune_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cands : List (Finset V)) :
    (unionReprune G cands).2 ≤ cands.length * Fintype.card V + 16 * Fintype.card V +
      18 * G.edgeFinset.card + 3 := by
  unfold unionReprune
  rcases hc : completeSeeds G (seedList cands) with ⟨D, c⟩
  simp only
  have hnd : (seedList cands).Nodup := by
    unfold seedList
    exact Finset.nodup_toList _
  have h1 := completeSeeds_steps_le G _ hnd D c hc
  have h2 := prune_steps_le G D
  have hsum : (cands.map Finset.card).sum ≤ cands.length * Fintype.card V := by
    have h := List.sum_le_length_nsmul (cands.map Finset.card) (Fintype.card V) (fun x hx => by
      obtain ⟨c', _, rfl⟩ := List.mem_map.mp hx
      exact Finset.card_le_univ c')
    simpa using h
  omega

end Vega

/-!
# The pendant and isolated cascade as a metered program

`_run_cascade` of `furones/tscc_ds_reduction.py` keeps a queue of vertices of `H`-degree at most one
and a set `in_q` of the vertices that were ever queued. Popping `v`:

* if `v` is no longer in `H` nothing happens;
* if `v` has no neighbour, the neighbours of `v` in `G` are read and `v` is removed;
* if `v` has one neighbour `u` and the domination guard holds, the neighbours of `v` in `G` are read,
  `v` is removed and `u` is queued if its degree is now at most one;
* otherwise `u` is forced: the neighbours of `u` are listed, each neighbour `w` of `u` is scanned for
  a neighbour outside `N_H[u]` (the scan is limited by an allowance of `CASCADE_SCAN_FACTOR · (n + m)`
  reads per call), `u`, `v` and the neighbours without an outside neighbour are removed, and the kept
  neighbours of degree at most one are queued.

The program is written for every domination guard and every choice of the neighbours that are kept:
`Oracle` gives the guard and the choice of the kept neighbours from the whole state, so the bound holds
for the choices of the Python. The steps are the entries read: `deg v + 1` for the guard, `deg_H u`
for the list and again for the set, the reads of the scans (at most what is left of the allowance),
`deg_H x + 1` for each removed vertex and one for each kept neighbour.

The bound is by potential: the entries in the queue plus the vertices never queued, four times the sum
of `deg x + 1` over the vertices of `H`, and the allowance left.
-/

namespace Vega

open Finset

structure Cas (V : Type*) where
  alive : Finset V
  queue : List V
  inq : Finset V
  budget : ℕ

/-- The guard and the choice of the kept neighbours, from the whole state. -/
structure Oracle (V : Type*) where
  guarded : Cas V → V → Bool
  keep : Cas V → V → V → Bool

/-- The neighbours of `x` in `H`, the subgraph of `G` induced by `alive`. -/
noncomputable def hn {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alive : Finset V) (x : V) : Finset V :=
  (G.neighborFinset x).filter (fun y => y ∈ alive)

noncomputable def hd {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alive : Finset V) (x : V) : ℕ :=
  (hn G alive x).card

theorem hd_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (alive : Finset V) (x : V) : hd G alive x ≤ G.degree x := by
  unfold hd hn
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- The sum of `deg x + 1` over `alive`. -/
noncomputable def aSum {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alive : Finset V) : ℕ :=
  ∑ x ∈ alive, (G.degree x + 1)

/-- The entries in the queue plus the vertices never queued. -/
noncomputable def casPhi {V : Type*} [DecidableEq V] [Fintype V] (st : Cas V) : ℕ :=
  st.queue.length + (Finset.univ \ st.inq).card

/-- Queueing `cands`: the ones not queued before are appended. -/
noncomputable def enqNew {V : Type*} [DecidableEq V] (queue : List V) (inq cands : Finset V) :
    List V × Finset V :=
  (queue ++ (cands.filter (fun w => w ∉ inq)).toList, inq ∪ cands)

theorem enqNew_phi {V : Type*} [DecidableEq V] [Fintype V] (queue : List V)
    (inq cands : Finset V) :
    (enqNew queue inq cands).1.length + (Finset.univ \ (enqNew queue inq cands).2).card =
      queue.length + (Finset.univ \ inq).card := by
  unfold enqNew
  dsimp only
  have hE : cands.filter (fun w => w ∉ inq) ⊆ Finset.univ \ inq := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, hx.2⟩
  have hU : inq ∪ cands = inq ∪ cands.filter (fun w => w ∉ inq) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hS : (Finset.univ : Finset V) \ (inq ∪ cands) =
      (Finset.univ \ inq) \ cands.filter (fun w => w ∉ inq) := by
    rw [hU]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  have hc := Finset.card_sdiff_add_card_eq_card hE
  rw [List.length_append, Finset.length_toList, hS]
  omega

/-- The guard holds: the neighbours of `v` in `G` are read, `v` is removed, and `u` is queued when its
degree is at most one. -/
noncomputable def guardStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Cas V) (v u : V) (q : List V) : Cas V × ℕ :=
  ({ alive := st.alive.erase v,
     queue := (enqNew q st.inq
       (if u ∈ st.alive.erase v ∧ hd G (st.alive.erase v) u ≤ 1 then {u} else ∅)).1,
     inq := (enqNew q st.inq
       (if u ∈ st.alive.erase v ∧ hd G (st.alive.erase v) u ≤ 1 then {u} else ∅)).2,
     budget := st.budget }, G.degree v + 4)

theorem guardStep_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st st' : Cas V) (v u : V) (q : List V) (a : ℕ)
    (hv : v ∈ st.alive) (h : guardStep G st v u q = (st', a)) :
    a + casPhi st' + 4 * aSum G st'.alive + st'.budget ≤
      q.length + 1 + (Finset.univ \ st.inq).card + 4 * aSum G st.alive + st.budget := by
  unfold guardStep at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hp := enqNew_phi q st.inq
    (if u ∈ st.alive.erase v ∧ hd G (st.alive.erase v) u ≤ 1 then {u} else ∅)
  have hA : (G.degree v + 1) + ∑ x ∈ st.alive.erase v, (G.degree x + 1) = aSum G st.alive :=
    Finset.add_sum_erase st.alive (fun x => G.degree x + 1) hv
  unfold casPhi aSum at *
  dsimp only
  omega

/-- The neighbours of `u` other than `v`. -/
noncomputable def forceW {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Cas V) (u v : V) : Finset V :=
  (hn G st.alive u).erase v

/-- The neighbours that are kept. -/
noncomputable def forceK {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Oracle V) (st : Cas V) (u v : V) : Finset V :=
  (forceW G st u v).filter (fun w => o.keep st u w = true)

/-- The removed vertices: `u`, `v` and the neighbours that are not kept. -/
noncomputable def forceR {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Oracle V) (st : Cas V) (u v : V) : Finset V :=
  insert u (insert v ((forceW G st u v).filter (fun w => ¬ (o.keep st u w = true))))

/-- The reads of the scans: what the scans would read, limited by the allowance. -/
noncomputable def forceC {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Cas V) (u v : V) : ℕ :=
  min st.budget (∑ w ∈ forceW G st u v, hd G st.alive w)

/-- The kept neighbours that are queued: those that are left with degree at most one. -/
noncomputable def forceCands {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Oracle V) (st : Cas V) (u v : V) : Finset V :=
  (forceK G o st u v).filter (fun w => w ∈ st.alive \ forceR G o st u v ∧
    hd G (st.alive \ forceR G o st u v) w ≤ 1)

/-- `u` is forced. -/
noncomputable def forceStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Oracle V) (st : Cas V) (v u : V) (q : List V) : Cas V × ℕ :=
  ({ alive := st.alive \ forceR G o st u v,
     queue := (enqNew q st.inq (forceCands G o st u v)).1,
     inq := (enqNew q st.inq (forceCands G o st u v)).2,
     budget := st.budget - forceC G st u v },
   1 + (G.degree v + 1) + 2 * (hd G st.alive u + 1) + forceC G st u v +
     ∑ x ∈ forceR G o st u v, (hd G st.alive x + 1) + (forceK G o st u v).card)

theorem forceStep_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : Oracle V) (st st' : Cas V) (v u : V) (q : List V) (a : ℕ)
    (hv : v ∈ st.alive) (hu : u ∈ hn G st.alive v) (h : forceStep G o st v u q = (st', a)) :
    a + casPhi st' + 4 * aSum G st'.alive + st'.budget ≤
      q.length + 1 + (Finset.univ \ st.inq).card + 4 * aSum G st.alive + st.budget := by
  unfold forceStep at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hu' : G.Adj v u ∧ u ∈ st.alive := by
    unfold hn at hu
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
    exact hu
  have huv : u ≠ v := fun h => G.ne_of_adj hu'.1 h.symm
  have hWsub : forceW G st u v ⊆ st.alive := by
    intro x hx
    unfold forceW hn at hx
    rw [Finset.mem_erase, Finset.mem_filter] at hx
    exact hx.2.2
  have hRsub : forceR G o st u v ⊆ st.alive := by
    intro x hx
    unfold forceR at hx
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with hx | hx | hx
    · rw [hx]
      exact hu'.2
    · rw [hx]
      exact hv
    · exact hWsub hx.1
  have hvX : v ∉ (forceW G st u v).filter (fun w => ¬ (o.keep st u w = true)) := by
    intro h
    have h1 := (Finset.mem_filter.mp h).1
    unfold forceW at h1
    exact (Finset.mem_erase.mp h1).1 rfl
  have huX : u ∉ insert v ((forceW G st u v).filter (fun w => ¬ (o.keep st u w = true))) := by
    intro h
    rw [Finset.mem_insert] at h
    rcases h with h | h
    · exact huv h
    · have h1 := (Finset.mem_filter.mp h).1
      unfold forceW hn at h1
      rw [Finset.mem_erase, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at h1
      exact G.irrefl h1.2.1
  have hsd := Finset.sum_sdiff hRsub (f := fun x => G.degree x + 1)
  have hRdeg : (G.degree u + 1) + (G.degree v + 1) ≤ ∑ x ∈ forceR G o st u v, (G.degree x + 1) := by
    unfold forceR
    rw [Finset.sum_insert huX, Finset.sum_insert hvX]
    omega
  have hRhd : ∑ x ∈ forceR G o st u v, (hd G st.alive x + 1) ≤
      ∑ x ∈ forceR G o st u v, (G.degree x + 1) :=
    Finset.sum_le_sum (fun x _ => by
      have := hd_le G st.alive x
      omega)
  have hK : (forceK G o st u v).card ≤ hd G st.alive u := by
    calc (forceK G o st u v).card ≤ (forceW G st u v).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (hn G st.alive u).card := Finset.card_erase_le
      _ = hd G st.alive u := rfl
  have hdu := hd_le G st.alive u
  have hC : forceC G st u v ≤ st.budget := Nat.min_le_left _ _
  have hp := enqNew_phi q st.inq (forceCands G o st u v)
  unfold casPhi aSum at *
  dsimp only
  omega

/-- One pop. -/
noncomputable def cascStep {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Oracle V) (st : Cas V) (v : V) (q : List V) : Cas V × ℕ :=
  if v ∉ st.alive then ({ st with queue := q }, 1)
  else if hd G st.alive v = 0 then
    ({ st with queue := q, alive := st.alive.erase v }, G.degree v + 3)
  else if 2 ≤ hd G st.alive v then ({ st with queue := q }, 1)
  else if hne : (hn G st.alive v).Nonempty then
    (if o.guarded st v = true then guardStep G st v hne.choose q
     else forceStep G o st v hne.choose q)
  else ({ st with queue := q }, 1)

theorem cascStep_spec {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : Oracle V) (st st' : Cas V) (v : V) (q : List V) (a : ℕ)
    (h : cascStep G o st v q = (st', a)) :
    a + casPhi st' + 4 * aSum G st'.alive + st'.budget ≤
      q.length + 1 + (Finset.univ \ st.inq).card + 4 * aSum G st.alive + st.budget := by
  unfold cascStep at h
  by_cases h1 : v ∉ st.alive
  · rw [ite_eq_left h1] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold casPhi
    dsimp only
    omega
  · rw [ite_eq_right h1] at h
    have hv : v ∈ st.alive := not_not.mp h1
    by_cases h2 : hd G st.alive v = 0
    · rw [ite_eq_left h2] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hA : (G.degree v + 1) + ∑ x ∈ st.alive.erase v, (G.degree x + 1) = aSum G st.alive :=
        Finset.add_sum_erase st.alive (fun x => G.degree x + 1) hv
      unfold casPhi aSum at *
      dsimp only
      omega
    · rw [ite_eq_right h2] at h
      by_cases h3 : 2 ≤ hd G st.alive v
      · rw [ite_eq_left h3] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        unfold casPhi
        dsimp only
        omega
      · rw [ite_eq_right h3] at h
        by_cases h4 : (hn G st.alive v).Nonempty
        · rw [dite_eq_left h4] at h
          by_cases h5 : o.guarded st v = true
          · rw [ite_eq_left h5] at h
            exact guardStep_spec G st st' v _ q a hv h
          · rw [ite_eq_right h5] at h
            exact forceStep_spec G o st st' v _ q a hv h4.choose_spec h
        · rw [dite_eq_right h4] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          unfold casPhi
          dsimp only
          omega

/-- The loop, with fuel. -/
noncomputable def cascRun {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : Oracle V) : ℕ → Cas V → Cas V × ℕ
  | 0, st => (st, 0)
  | f + 1, st =>
    match st.queue, st with
    | [], _ => (st, 1)
    | v :: q, _ =>
      match cascStep G o st v q with
      | (st', a) =>
        match cascRun G o f st' with
        | (st'', b) => (st'', a + b)

/-- The loop takes at most `casPhi + 4 · aSum + budget + 1` steps. -/
theorem cascRun_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : Oracle V) :
    ∀ (f : ℕ) (st st' : Cas V) (b : ℕ), cascRun G o f st = (st', b) →
      b ≤ casPhi st + 4 * aSum G st.alive + st.budget + 1 := by
  intro f
  induction f with
  | zero =>
    intro st st' b h
    simp only [cascRun, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    omega
  | succ f ih =>
    intro st st' b h
    simp only [cascRun] at h
    rcases hq : st.queue with _ | ⟨v, q⟩
    · simp only [hq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      omega
    · simp only [hq] at h
      rcases hs : cascStep G o st v q with ⟨s1, a1⟩
      rcases hr : cascRun G o f s1 with ⟨s2, b2⟩
      simp only [hs, hr, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 := cascStep_spec G o st s1 v q a1 hs
      have h2 := ih s1 s2 b2 hr
      have h3 : casPhi st = q.length + 1 + (Finset.univ \ st.inq).card := by
        unfold casPhi
        rw [hq]
        simp only [List.length_cons]
      omega

/-- The cascade, from a state whose queue is a sublist of the queued set and whose allowance is at
most `8 (n + m)`, takes at most `13 n + 16 m + 1` steps. -/
theorem cascade_steps_le {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : Oracle V) (f : ℕ) (st st' : Cas V) (b : ℕ)
    (hq : st.queue.length ≤ st.inq.card)
    (hb : st.budget ≤ 8 * (Fintype.card V + G.edgeFinset.card))
    (h : cascRun G o f st = (st', b)) :
    b ≤ 13 * Fintype.card V + 16 * G.edgeFinset.card + 1 := by
  have h1 := cascRun_steps_le G o f st st' b h
  have h2 : casPhi st ≤ Fintype.card V := by
    unfold casPhi
    rw [Finset.card_univ_sdiff]
    have := Finset.card_le_univ st.inq
    omega
  have h3 : aSum G st.alive ≤ 2 * G.edgeFinset.card + Fintype.card V := by
    unfold aSum
    have h' := Finset.sum_le_sum_of_subset (f := fun x => G.degree x + 1)
      (Finset.subset_univ st.alive)
    have h'' := sum_degree_succ G
    omega
  omega

end Vega

/-!
# The steps of the whole of Furones, over the programs

The strategies that are written as metered programs enter with the steps their program takes
(`reverseDelete`, `closedDegree`, `maxCoverage`, `lowDegreeWitness`, `mediumDegreeWitness`,
`ownerWitness`, `spanningForestSteps`, `bipartitePass`, `fourSeeds`, `unionReprune`, the cascade).
`baker_ptas` enters with the cited bound of Baker, the other passes of `baker_tscc`, the
construction of the auxiliary graph, the `record` of each candidate and the two swap searches enter
as before.
-/

namespace Vega

/-- The steps of the whole of Furones are linear in `n + m`, for every graph and every resolution
of the choices of the programs (the order inside a bucket, the guard and the kept neighbour of the
cascade, the sets of the dynamic program, the states of the swap searches).
The constant is `8 (s₁ + 4) + 8 (s₂ + 4) + s + 8 c + 1600`, for `s₁` and `s₂` seeds of the two
guided families, `s` candidates of `union_reprune` and the constant `c` of the cited bound of Baker.
-/
theorem furones_programs_linear {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (seeds₁ seeds₂ : List (Finset V))
    (D₁ D₂ : Finset V → Finset V) (D : Finset V) (pos pos₁ pos₂ : V → ℕ)
    (r₁ r₂ r₃ r₄ : RDMode) [DecidableRel (forestGraph G).Adj] (S : Finset V)
    (cands : List (Finset V))
    (bakerSteps : ℕ → ℕ → ℕ) (c nK : ℕ) (hB : BakerSteps bakerSteps c)
    (hK : nK ≤ Fintype.card V)
    (o : Oracle V) (f : ℕ) (st st' : Cas V) (b : ℕ)
    (hq : st.queue.length ≤ st.inq.card)
    (hb : st.budget ≤ 8 * (Fintype.card V + G.edgeFinset.card))
    (hr : cascRun G o f st = (st', b))
    (go₁ go₂ : Fin 4 → ℕ → Bool) (st₁ st₂ : Fin 4 → ℕ → IterState V) (fuel₁ fuel₂ : Fin 4 → ℕ) :
    (∑ I ∈ guidedFamily X seeds₁, pyChoiceSteps G X I (D₁ I)) +
      (∑ I ∈ guidedFamily X seeds₂, pyChoiceSteps G X I (D₂ I)) +
      ((reverseDelete G r₁).2 + (reverseDelete G r₂).2 + (reverseDelete G r₃).2 +
        (reverseDelete G r₄).2 + (closedDegree G).2 + (maxCoverage G).2 +
        (lowDegreeWitness G).2 + (mediumDegreeWitness G).2 +
        (ownerWitness G pos₁ OwnerMode.late).2 + (ownerWitness G pos₂ OwnerMode.early).2 +
        spanningForestSteps G (forestGraph G) S + (bipartitePass G).2 + (fourSeeds G).2 +
        (unionReprune G cands).2 + (b + Fintype.card V)) +
      (opsSteps G (withRecord (bakerOps D) D) + bakerSteps nK 1 +
        opsSteps G (auxiliaryOps D) + 19 * opsSteps G (recordOps D)) +
      auxGraphSteps G pos + callWork G go₁ st₁ fuel₁ + callWork G go₂ st₂ fuel₂ ≤
    (8 * (seeds₁.length + 4) + 8 * (seeds₂.length + 4) + cands.length + 8 * c + 1600) *
      (Fintype.card V + G.edgeFinset.card) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hc : ∀ s : ℕ, (s + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card) ≤
      8 * (s + 4) * (Fintype.card V + G.edgeFinset.card) := by
    intro s
    calc (s + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card)
        ≤ (s + 4) * (8 * (Fintype.card V + G.edgeFinset.card)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 8 * (s + 4) * (Fintype.card V + G.edgeFinset.card) := by ring
  have h1 := (pyChoiceSteps_total G X seeds₁ D₁).trans (hc seeds₁.length)
  have h2 := (pyChoiceSteps_total G X seeds₂ D₂).trans (hc seeds₂.length)
  have p1 := reverseDelete_steps_le G r₁
  have p2 := reverseDelete_steps_le G r₂
  have p3 := reverseDelete_steps_le G r₃
  have p4 := reverseDelete_steps_le G r₄
  have p5 := closedDegree_steps_le G
  have p6 := maxCoverage_steps_le G
  have p7 := lowDegreeWitness_steps_le G
  have p8 := mediumDegreeWitness_steps_le G
  have p9 := ownerWitness_steps_le G pos₁ OwnerMode.late
  have p10 := ownerWitness_steps_le G pos₂ OwnerMode.early
  have p11 := spanningForest_forest_steps_le G S
  have p12 := bipartitePass_steps_le G
  have p13 := fourSeeds_steps_le G
  have p14 := unionReprune_steps_le G cands
  have p15 := cascade_steps_le G o f st st' b hq hb hr
  have q1 := bakerStrategy_steps_le G D bakerSteps c nK hB hK
  have q2 := auxiliary_steps_le G D
  have q3 := opsSteps_le_of_length G (recordOps D) 7 (by rw [recordOps_length])
  have q4 := auxGraphSteps_le G pos
  have q5 := callWork_le G go₁ st₁ fuel₁
  have q6 := callWork_le G go₂ st₂ fuel₂
  have e : (8 * (seeds₁.length + 4) + 8 * (seeds₂.length + 4) + cands.length + 8 * c + 1600) *
      (Fintype.card V + G.edgeFinset.card) =
      8 * (seeds₁.length + 4) * (Fintype.card V + G.edgeFinset.card) +
      8 * (seeds₂.length + 4) * (Fintype.card V + G.edgeFinset.card) +
      cands.length * (Fintype.card V + G.edgeFinset.card) +
      c * (8 * (Fintype.card V + G.edgeFinset.card)) +
      1600 * (Fintype.card V + G.edgeFinset.card) := by ring
  have hu : cands.length * Fintype.card V ≤ cands.length * (Fintype.card V + G.edgeFinset.card) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hb8 : c * (8 ^ 1 * 1 * Fintype.card V) ≤ c * (8 * (Fintype.card V + G.edgeFinset.card)) := by
    apply Nat.mul_le_mul_left
    omega
  rw [e]
  omega

end Vega


/-!
# The strategies return dominating sets

`Vega.Metered` and `Vega.MeteredSweeps` prove the steps of the strategies as programs. This module
proves that their output dominates the graph, for `reverseDelete` (the four modes),
`closedDegree`, `lowDegreeWitness` and `mediumDegreeWitness`.

* `prune`, and `reverseDelete`, which starts from all the vertices, run the loop of `delStep`; the
  loop keeps a table that is the number of selected vertices in each closed neighbourhood
  (`cntOf`), and deletes a vertex only when every vertex of its closed neighbourhood has count at
  least two. The invariant `DelInv` (the table is `cntOf`, and every count is at least one) is kept
  by `delStep` (`delStep_inv`), and a set whose counts are at least one dominates the graph
  (`isDominating_of_cnt`): `prune_dominating`, `reverseDelete_dominating`.
* The sweep of `cdStep` keeps a chosen set and a dominated set. The invariant `CdInv` (every
  dominated vertex is chosen or adjacent to a chosen vertex) is kept (`cdStep_inv`), and every
  vertex of the list is in the dominated set at the end (`runLoop_cover`), so a sweep over all the
  vertices returns a dominating set (`cdLoop_dominating`); then `closedDegree_dominating`,
  `scoreSweep_dominating`, `lowDegreeWitness_dominating`.
* `mediumDegreeWitness` returns the empty set when no vertex has degree at most `avgThreshold`;
  a graph with a vertex has one (`exists_low_degree`), so `mediumDegreeWitness_dominating`.

`maxCoverage` is in `Vega.CorrectMaxCoverage`.
-/

namespace Vega

open Finset

/-- A property of the state kept by every iteration of a loop holds at the end. -/
theorem runLoop_inv {α V : Type*} (f : α → V → α × ℕ) (P : α → Prop)
    (hf : ∀ a v, P a → P (f a v).1) (init : α) (h0 : P init) (l : List V) :
    P (runLoop f init l).1 := by
  unfold runLoop
  have key : ∀ (l : List V) (p : α × ℕ), P p.1 →
      P (l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) p).1 := by
    intro l
    induction l with
    | nil => intro p hp; exact hp
    | cons v l ih =>
      intro p hp
      rw [List.foldl_cons]
      exact ih _ (hf p.1 v hp)
  exact key l (init, 0) h0

theorem runLoop_mono {α V : Type*} (f : α → V → α × ℕ) (Cov : α → V → Prop)
    (hmono : ∀ a v x, Cov a x → Cov (f a v).1 x) :
    ∀ (l : List V) (p : α × ℕ) (x : V), Cov p.1 x →
      Cov (l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) p).1 x := by
  intro l
  induction l with
  | nil => intro p x h; exact h
  | cons v l ih =>
    intro p x h
    rw [List.foldl_cons]
    exact ih _ x (hmono p.1 v x h)

/-- If an iteration never forgets and always records its vertex, every vertex of the list is
recorded at the end. -/
theorem runLoop_cover {α V : Type*} (f : α → V → α × ℕ) (Cov : α → V → Prop)
    (hmono : ∀ a v x, Cov a x → Cov (f a v).1 x) (hnew : ∀ a v, Cov (f a v).1 v)
    (init : α) (l : List V) : ∀ x ∈ l, Cov (runLoop f init l).1 x := by
  unfold runLoop
  have key : ∀ (l : List V) (p : α × ℕ), ∀ x ∈ l,
      Cov (l.foldl (fun q v => ((f q.1 v).1, q.2 + (f q.1 v).2)) p).1 x := by
    intro l
    induction l with
    | nil => intro p x hx; simp at hx
    | cons v l ih =>
      intro p x hx
      rw [List.foldl_cons]
      rcases List.mem_cons.1 hx with h | h
      · rw [h]
        exact runLoop_mono f Cov hmono l _ v (hnew p.1 v)
      · exact ih _ x h
  exact key l (init, 0)

theorem mem_cn {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v u : V) : u ∈ cn G v ↔ u = v ∨ G.Adj v u := by
  unfold cn
  rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]

theorem mem_cn_comm {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : u ∈ cn G v ↔ v ∈ cn G u := by
  rw [mem_cn, mem_cn]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

theorem one_le_cntOf_iff {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (u : V) :
    1 ≤ cntOf G S u ↔ ∃ x ∈ S, x ∈ cn G u := by
  unfold cntOf
  show 0 < _ ↔ _
  rw [Finset.card_pos]
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_filter] at hx
    exact ⟨x, hx.2, hx.1⟩
  · rintro ⟨x, hx, hxc⟩
    exact ⟨x, Finset.mem_filter.2 ⟨hxc, hx⟩⟩

/-- A set whose every closed neighbourhood meets it dominates the graph. -/
theorem isDominating_of_cnt {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (h : ∀ u, 1 ≤ cntOf G S u) : IsDominating G S := by
  intro u
  obtain ⟨x, hx, hxc⟩ := (one_le_cntOf_iff G S u).1 (h u)
  rcases (mem_cn G u x).1 hxc with h1 | h1
  · left
    rw [← h1]
    exact hx
  · right
    exact ⟨x, hx, h1.symm⟩

theorem cnt_of_isDominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (h : IsDominating G S) (u : V) : 1 ≤ cntOf G S u := by
  rw [one_le_cntOf_iff]
  rcases h u with h1 | ⟨y, hy, hadj⟩
  · exact ⟨u, h1, (mem_cn G u u).2 (Or.inl rfl)⟩
  · exact ⟨y, hy, (mem_cn G u y).2 (Or.inr hadj.symm)⟩

theorem cntOf_erase {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v u : V) (hv : v ∈ S) :
    cntOf G (S.erase v) u = if u ∈ cn G v then cntOf G S u - 1 else cntOf G S u := by
  unfold cntOf
  by_cases hu : u ∈ cn G v
  · rw [ite_eq_left hu]
    have hvu : v ∈ cn G u := (mem_cn_comm G u v).1 hu
    have h2 : (cn G u).filter (fun x => x ∈ S.erase v) =
        ((cn G u).filter (fun x => x ∈ S)).erase v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [h2, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hvu, hv⟩)]
  · rw [ite_eq_right hu]
    have hvu : v ∉ cn G u := fun h => hu ((mem_cn_comm G u v).2 h)
    congr 1
    apply Finset.filter_congr
    intro x hx
    rw [Finset.mem_erase]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun hxv => hvu (by rw [← hxv]; exact hx), h⟩

theorem cntOf_univ {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : cntOf G Finset.univ u = G.degree u + 1 := by
  unfold cntOf
  have h1 : (cn G u).filter (fun x => x ∈ (Finset.univ : Finset V)) = cn G u :=
    Finset.filter_true_of_mem (fun x _ => Finset.mem_univ x)
  rw [h1]
  have hn : u ∉ G.neighborFinset u := by
    rw [SimpleGraph.mem_neighborFinset]
    exact G.irrefl
  unfold cn
  rw [Finset.card_insert_eq_ite, ite_eq_right hn, SimpleGraph.card_neighborFinset_eq_degree]

/-- The invariant of the deletion loop: the table is the number of selected vertices in each
closed neighbourhood, and each count is at least one. -/
def DelInv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Finset V × (V → ℕ)) : Prop :=
  (∀ u, st.2 u = cntOf G st.1 u) ∧ ∀ u, 1 ≤ st.2 u

theorem delStep_inv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Finset V × (V → ℕ)) (v : V) (h : DelInv G a) :
    DelInv G (delStep G a v).1 := by
  unfold delStep
  by_cases hv : v ∈ a.1
  · by_cases hall : ∀ u ∈ cn G v, 2 ≤ a.2 u
    · rw [ite_eq_left hv, ite_eq_left hall]
      refine ⟨fun u => ?_, fun u => ?_⟩
      · show (if u ∈ cn G v then a.2 u - 1 else a.2 u) = cntOf G (a.1.erase v) u
        rw [cntOf_erase G a.1 v u hv, h.1 u]
      · show 1 ≤ (if u ∈ cn G v then a.2 u - 1 else a.2 u)
        by_cases hu : u ∈ cn G v
        · rw [ite_eq_left hu]
          have h2 := hall u hu
          omega
        · rw [ite_eq_right hu]
          exact h.2 u
    · rw [ite_eq_left hv, ite_eq_right hall]
      exact h
  · rw [ite_eq_right hv]
    exact h

/-- Deleting redundant vertices keeps a dominating set dominating. -/
theorem prune_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (hD : IsDominating G D) :
    IsDominating G (prune G D).1 := by
  have h0 : DelInv G (D, cntOf G D) := ⟨fun u => rfl, cnt_of_isDominating G D hD⟩
  have h1 := runLoop_inv (delStep G) (DelInv G) (fun a v h => delStep_inv G a v h)
    (D, cntOf G D) h0 D.toList
  show IsDominating G (runLoop (delStep G) (D, cntOf G D) D.toList).1.1
  refine isDominating_of_cnt G _ (fun u => ?_)
  have h2 := h1.1 u
  have h3 := h1.2 u
  omega

/-- Every mode of `reverse_delete_dominating_set` returns a dominating set. -/
theorem reverseDelete_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (mode : RDMode) : IsDominating G (reverseDelete G mode).1 := by
  have h0 : DelInv G ((Finset.univ : Finset V), (fun u => G.degree u + 1)) :=
    ⟨fun u => (cntOf_univ G u).symm, fun u => Nat.le_add_left 1 _⟩
  have h1 := runLoop_inv (delStep G) (DelInv G) (fun a v h => delStep_inv G a v h)
    ((Finset.univ : Finset V), (fun u => G.degree u + 1)) h0 (rdOrder G mode)
  show IsDominating G (runLoop (delStep G) ((Finset.univ : Finset V), (fun u => G.degree u + 1))
    (rdOrder G mode)).1.1
  refine isDominating_of_cnt G _ (fun u => ?_)
  have h2 := h1.1 u
  have h3 := h1.2 u
  omega

/-- The invariant of the sweep: every dominated vertex is chosen or adjacent to a chosen one. -/
def CdInv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : Finset V × Finset V) : Prop :=
  ∀ u ∈ st.2, u ∈ st.1 ∨ ∃ x ∈ st.1, G.Adj x u

theorem cdStep_inv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Finset V × Finset V) (v : V) (h : CdInv G a) :
    CdInv G (cdStep G a v).1 := by
  unfold cdStep
  by_cases h1 : a.2.card = Fintype.card V
  · rw [ite_eq_left h1]
    exact h
  · rw [ite_eq_right h1]
    by_cases h2 : ∀ u ∈ cn G v, u ∈ a.2
    · rw [ite_eq_left h2]
      exact h
    · rw [ite_eq_right h2]
      intro u hu
      show u ∈ insert v a.1 ∨ ∃ x ∈ insert v a.1, G.Adj x u
      have hu' : u ∈ a.2 ∪ cn G v := hu
      rcases Finset.mem_union.1 hu' with hu1 | hu1
      · rcases h u hu1 with h3 | ⟨x, hx, hax⟩
        · exact Or.inl (Finset.mem_insert_of_mem h3)
        · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, hax⟩
      · rcases (mem_cn G v u).1 hu1 with h3 | h3
        · left
          rw [h3]
          exact Finset.mem_insert_self v a.1
        · exact Or.inr ⟨v, Finset.mem_insert_self v a.1, h3⟩

theorem cdStep_mono {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Finset V × Finset V) (v x : V) (hx : x ∈ a.2) :
    x ∈ (cdStep G a v).1.2 := by
  unfold cdStep
  by_cases h1 : a.2.card = Fintype.card V
  · rw [ite_eq_left h1]
    exact hx
  · rw [ite_eq_right h1]
    by_cases h2 : ∀ u ∈ cn G v, u ∈ a.2
    · rw [ite_eq_left h2]
      exact hx
    · rw [ite_eq_right h2]
      exact Finset.mem_union_left _ hx

theorem cdStep_new {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Finset V × Finset V) (v : V) : v ∈ (cdStep G a v).1.2 := by
  unfold cdStep
  by_cases h1 : a.2.card = Fintype.card V
  · rw [ite_eq_left h1]
    show v ∈ a.2
    rw [Finset.eq_univ_of_card a.2 h1]
    exact Finset.mem_univ v
  · rw [ite_eq_right h1]
    by_cases h2 : ∀ u ∈ cn G v, u ∈ a.2
    · rw [ite_eq_left h2]
      exact h2 v ((mem_cn G v v).2 (Or.inl rfl))
    · rw [ite_eq_right h2]
      exact Finset.mem_union_right _ ((mem_cn G v v).2 (Or.inl rfl))

/-- A sweep over a list that contains every vertex returns a dominating set. -/
theorem cdLoop_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (hl : ∀ v, v ∈ l) :
    IsDominating G (runLoop (cdStep G) ((∅ : Finset V), (∅ : Finset V)) l).1.1 := by
  have h1 := runLoop_inv (cdStep G) (CdInv G) (fun a v h => cdStep_inv G a v h)
    ((∅ : Finset V), (∅ : Finset V)) (fun u hu => by simp at hu) l
  have h2 := runLoop_cover (cdStep G) (fun (a : Finset V × Finset V) x => x ∈ a.2)
    (fun a v x hx => cdStep_mono G a v x hx) (fun a v => cdStep_new G a v)
    ((∅ : Finset V), (∅ : Finset V)) l
  intro u
  exact h1 u (h2 u (hl u))

theorem mem_of_perm_univ {V : Type*} [DecidableEq V] [Fintype V] (l : List V)
    (h : l.Perm (Finset.univ : Finset V).toList) : ∀ v, v ∈ l := fun v =>
  h.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ v))

/-- `greedy_closed_degree_dominating_set` returns a dominating set. -/
theorem closedDegree_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsDominating G (closedDegree G).1 := by
  unfold closedDegree
  exact prune_dominating G _
    (cdLoop_dominating G (cdOrder G) (mem_of_perm_univ _ (cdOrder_perm G)))

/-- The score sweeps return dominating sets, for every score. -/
theorem scoreSweep_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (score : V → ℕ) (setup : ℕ) :
    IsDominating G (scoreSweep G score setup).1 := by
  unfold scoreSweep
  exact prune_dominating G _
    (cdLoop_dominating G (sweepOrder score) (mem_of_perm_univ _ (sweepOrder_perm score)))

theorem lowDegreeWitness_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsDominating G (lowDegreeWitness G).1 := by
  unfold lowDegreeWitness
  exact scoreSweep_dominating G _ _

/-- A graph with a vertex has a vertex of degree at most `avgThreshold`. -/
theorem exists_low_degree {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : Nonempty V) : ∃ w, G.degree w ≤ avgThreshold G := by
  by_contra hcon
  push_neg at hcon
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.2 hV
  have hall : ∀ w : V, avgThreshold G + 1 ≤ G.degree w := fun w => hcon w
  have hsum : Fintype.card V * (avgThreshold G + 1) ≤ 2 * G.edgeFinset.card := by
    calc Fintype.card V * (avgThreshold G + 1) = ∑ w : V, (avgThreshold G + 1) := by simp
      _ ≤ ∑ w : V, G.degree w := Finset.sum_le_sum (fun w _ => hall w)
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have h1 : (2 * G.edgeFinset.card) / max 1 (Fintype.card V) ≤ avgThreshold G := by
    unfold avgThreshold
    exact le_max_right _ _
  have h2 : max 1 (Fintype.card V) = Fintype.card V := max_eq_right hn
  rw [h2] at h1
  have h3 := Nat.lt_mul_div_succ (2 * G.edgeFinset.card) hn
  have h4 : Fintype.card V * ((2 * G.edgeFinset.card) / Fintype.card V + 1) ≤
      Fintype.card V * (avgThreshold G + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ h1)
  exact lt_irrefl _ (lt_of_lt_of_le h3 (le_trans h4 hsum))

theorem mediumDegreeWitness_dominating {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : IsDominating G (mediumDegreeWitness G).1 := by
  unfold mediumDegreeWitness
  split_ifs with h
  · exact scoreSweep_dominating G _ _
  · by_cases hV : Nonempty V
    · exfalso
      apply h
      obtain ⟨w, hw⟩ := exists_low_degree G hV
      exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩⟩
    · intro v
      exact absurd ⟨v⟩ hV

end Vega

/-!
# `maxCoverage` returns a dominating set

`Vega.MeteredCover` writes `greedy_max_coverage_dominating_set` as a program with a lazy bucket
queue. This module proves that its output dominates the graph.

The state of the queue (`CovState`) satisfies three invariants at the beginning of each round.

* `CovR`: a vertex is undominated exactly when it is neither selected nor adjacent to a selected
  vertex.
* `CovL`: the gain of an unselected vertex is at least the number of undominated vertices of its
  closed neighbourhood.
* `CovBex`: an unselected vertex of positive gain `g` has `g` at most the pointer `top`, and an
  entry in the bucket `g`.

Popping discards stale entries without touching the entry of any vertex of positive gain
(`popNext_inv`), and when the pointer reaches `0` no unselected vertex has positive gain
(`popNext_none`). While a vertex `w` becomes dominated, the gains of the vertices of its closed
neighbourhood are decremented one at a time, so the lower bound holds with a slack of one for the
vertices still to be decremented (`CovSl`, `decLoop_inv`). If the queue returned nothing while a
vertex `u` is undominated, `u` would be unselected with gain at least one (`CovL`), against
`CovBex` and the pointer `0`. The rounds therefore end with no undominated vertex, after at most
`n` selections (`coverRun_dominating`), and the pruning keeps the set dominating
(`maxCoverage_dominating`).
-/

namespace Vega

open Finset

/-- `CovBex ex st`: every unselected vertex `z`, other than `ex`, with positive gain `g`, has
`g ≤ top` and an entry in the bucket `g`. -/
def CovBex {V : Type*} (ex : Option V) (st : CovState V) : Prop :=
  ∀ z, z ∉ st.sel → ex ≠ some z → 1 ≤ st.gain z →
    st.gain z ≤ st.top ∧ z ∈ st.buckets (st.gain z)

/-- A vertex is undominated exactly when no selected vertex is in its closed neighbourhood. -/
def CovR {V : Type*} (G : SimpleGraph V) (st : CovState V) : Prop :=
  ∀ x, x ∈ st.und ↔ ¬ (x ∈ st.sel ∨ ∃ y ∈ st.sel, G.Adj y x)

/-- The gain is at least the number of undominated vertices of the closed neighbourhood. -/
def CovL {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : CovState V) : Prop :=
  ∀ z, z ∉ st.sel → ((cn G z).filter (fun x => x ∈ st.und)).card ≤ st.gain z

/-- `CovL` with a slack of one for the vertices of the list. -/
def CovSl {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : CovState V) (zs : List V) : Prop :=
  ∀ z, z ∉ st.sel →
    ((cn G z).filter (fun x => x ∈ st.und)).card + (if z ∈ zs then 1 else 0) ≤ st.gain z

theorem covSl_nil {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st : CovState V) (h : CovSl G st []) : CovL G st := by
  intro z hz
  have := h z hz
  simpa using this

theorem bex_mono {V : Type*} (st : CovState V) (h : CovBex none st) (ex : Option V) :
    CovBex ex st :=
  fun z hz _ h1 => h z hz (fun h' => by cases h') h1

theorem bex_pop {V : Type*} [DecidableEq V] (st : CovState V) (c : V) (rest : List V)
    (hb : st.buckets st.top = c :: rest) (ex : Option V) (hB : CovBex ex st)
    (hc : ex = some c ∨ c ∈ st.sel ∨ st.gain c ≠ st.top) :
    CovBex ex { st with buckets := Function.update st.buckets st.top rest } := by
  intro z hz hex h1
  obtain ⟨h2, h3⟩ := hB z hz hex h1
  refine ⟨h2, ?_⟩
  show z ∈ Function.update st.buckets st.top rest (st.gain z)
  rw [Function.update_apply]
  by_cases hg : st.gain z = st.top
  · rw [ite_eq_left hg]
    have h4 : z ∈ c :: rest := by
      rw [← hb]
      rw [hg] at h3
      exact h3
    rcases List.mem_cons.mp h4 with h5 | h5
    · exfalso
      rcases hc with h | h | h
      · exact hex (by rw [h5]; exact h)
      · exact hz (by rw [h5]; exact h)
      · apply h
        rw [← h5]
        exact hg
    · exact h5
  · rw [ite_eq_right hg]
    exact h3

theorem bex_down {V : Type*} (st : CovState V) (h0 : st.top ≠ 0) (hb : st.buckets st.top = [])
    (ex : Option V) (hB : CovBex ex st) : CovBex ex { st with top := st.top - 1 } := by
  intro z hz hex h1
  obtain ⟨h2, h3⟩ := hB z hz hex h1
  have hne : st.gain z ≠ st.top := by
    intro hg
    rw [hg, hb] at h3
    simp at h3
  refine ⟨?_, h3⟩
  show st.gain z ≤ st.top - 1
  omega

theorem popNext_inv {V : Type*} [DecidableEq V] :
    ∀ (fuel : ℕ) (st : CovState V) (o : Option V) (sp : CovState V) (k : ℕ),
      popNext fuel st = (o, sp, k) → CovBex none st →
      sp.gain = st.gain ∧ sp.sel = st.sel ∧ sp.und = st.und ∧ CovBex o sp := by
  intro fuel
  induction fuel with
  | zero =>
    intro st o sp k h hB
    simp only [popNext, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, hB⟩
  | succ f ih =>
    intro st o sp k h hB
    simp only [popNext] at h
    by_cases h0 : st.top = 0
    · rw [ite_eq_left h0] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, hB⟩
    · rw [ite_eq_right h0] at h
      rcases hb : st.buckets st.top with _ | ⟨c, rest⟩
      · simp only [hb] at h
        rcases hr : popNext f { st with top := st.top - 1 } with ⟨o', sp', k'⟩
        simp only [hr, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨a1, a2, a3, a4⟩ := ih _ _ _ _ hr (bex_down st h0 hb none hB)
        exact ⟨a1, a2, a3, a4⟩
      · simp only [hb] at h
        by_cases hc : c ∈ st.sel ∨ st.gain c ≠ st.top
        · rw [ite_eq_left hc] at h
          rcases hr : popNext f
              { st with buckets := Function.update st.buckets st.top rest } with ⟨o', sp', k'⟩
          simp only [hr, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨a1, a2, a3, a4⟩ :=
            ih _ _ _ _ hr (bex_pop st c rest hb none hB (Or.inr hc))
          exact ⟨a1, a2, a3, a4⟩
        · rw [ite_eq_right hc] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨rfl, rfl, rfl,
            bex_pop st c rest hb (some c) (bex_mono st hB _) (Or.inl rfl)⟩

/-- When the queue returns nothing, the pointer is `0`, if the fuel is large enough. -/
theorem popNext_none {V : Type*} [DecidableEq V] :
    ∀ (fuel : ℕ) (st : CovState V) (sp : CovState V) (k : ℕ),
      popNext fuel st = (none, sp, k) → covPhi st + st.top < fuel → sp.top = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st sp k h hlt
    omega
  | succ f ih =>
    intro st sp k h hlt
    simp only [popNext] at h
    by_cases h0 : st.top = 0
    · rw [ite_eq_left h0] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, rfl, _⟩ := h
      exact h0
    · rw [ite_eq_right h0] at h
      rcases hb : st.buckets st.top with _ | ⟨c, rest⟩
      · simp only [hb] at h
        rcases hr : popNext f { st with top := st.top - 1 } with ⟨o', sp', k'⟩
        simp only [hr, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hp := covPhi_dec_top st h0 hb
        refine ih _ _ _ hr ?_
        show covPhi { st with top := st.top - 1 } + (st.top - 1) < f
        rw [hp]
        omega
      · simp only [hb] at h
        have hp := covPhi_pop st c rest hb
        by_cases hc : c ∈ st.sel ∨ st.gain c ≠ st.top
        · rw [ite_eq_left hc] at h
          rcases hr : popNext f
              { st with buckets := Function.update st.buckets st.top rest } with ⟨o', sp', k'⟩
          simp only [hr, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ih _ _ _ hr ?_
          show covPhi { st with buckets := Function.update st.buckets st.top rest } + st.top < f
          omega
        · rw [ite_eq_right hc] at h
          exact absurd h (by simp)

theorem decStep_gain {V : Type*} [DecidableEq V] (st : CovState V) (z : V) (st' : CovState V)
    (a : ℕ) (h : decStep st z = (st', a)) :
    ∀ x, st'.gain x = if x = z ∧ z ∉ st.sel then st.gain x - 1 else st.gain x := by
  intro x
  unfold decStep at h
  split_ifs at h with h1 h2
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [h1]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    by_cases hxz : x = z <;> simp [Function.update_apply, hxz, h1]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    by_cases hxz : x = z <;> simp [Function.update_apply, hxz, h1]

theorem decStep_B {V : Type*} [DecidableEq V] (st : CovState V) (z : V) (st' : CovState V)
    (a : ℕ) (h : decStep st z = (st', a)) (hB : CovBex none st) : CovBex none st' := by
  unfold decStep at h
  split_ifs at h with h1 h2
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hB
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro x hx _ hg
    have hx' : x ∉ st.sel := hx
    by_cases hxz : x = z
    · have hgx : Function.update st.gain z (st.gain z - 1) x = st.gain z - 1 := by
        rw [hxz]
        simp
      have hgz : 1 ≤ st.gain z := by omega
      have hb := hB z h1 (fun h' => by cases h') hgz
      show Function.update st.gain z (st.gain z - 1) x ≤ st.top ∧
        x ∈ Function.update st.buckets (st.gain z - 1) (z :: st.buckets (st.gain z - 1))
          (Function.update st.gain z (st.gain z - 1) x)
      rw [hgx]
      have hb1 := hb.1
      refine ⟨by omega, ?_⟩
      rw [Function.update_apply, ite_eq_left rfl, hxz]
      simp
    · have hgx : Function.update st.gain z (st.gain z - 1) x = st.gain x := by
        simp [Function.update_apply, hxz]
      have hg1 : 1 ≤ Function.update st.gain z (st.gain z - 1) x := hg
      rw [hgx] at hg1
      obtain ⟨b1, b2⟩ := hB x hx' (fun h' => by cases h') hg1
      show Function.update st.gain z (st.gain z - 1) x ≤ st.top ∧
        x ∈ Function.update st.buckets (st.gain z - 1) (z :: st.buckets (st.gain z - 1))
          (Function.update st.gain z (st.gain z - 1) x)
      rw [hgx]
      refine ⟨b1, ?_⟩
      rw [Function.update_apply]
      split_ifs with h3
      · have h4 : x ∈ st.buckets (st.gain z - 1) := by
          rw [← h3]
          exact b2
        exact List.mem_cons_of_mem _ h4
      · exact b2
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro x hx _ hg
    have hx' : x ∉ st.sel := hx
    by_cases hxz : x = z
    · exfalso
      have hgx : Function.update st.gain z (st.gain z - 1) x = st.gain z - 1 := by
        rw [hxz]
        simp
      have hg1 : 1 ≤ Function.update st.gain z (st.gain z - 1) x := hg
      rw [hgx] at hg1
      exact h2 hg1
    · have hgx : Function.update st.gain z (st.gain z - 1) x = st.gain x := by
        simp [Function.update_apply, hxz]
      have hg1 : 1 ≤ Function.update st.gain z (st.gain z - 1) x := hg
      rw [hgx] at hg1
      obtain ⟨b1, b2⟩ := hB x hx' (fun h' => by cases h') hg1
      show Function.update st.gain z (st.gain z - 1) x ≤ st.top ∧
        x ∈ st.buckets (Function.update st.gain z (st.gain z - 1) x)
      rw [hgx]
      exact ⟨b1, b2⟩

theorem decLoop_inv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (zs : List V) (st st' : CovState V) (a : ℕ), decLoop zs st = (st', a) → zs.Nodup →
      CovSl G st zs → CovBex none st → CovL G st' ∧ CovBex none st' := by
  intro zs
  induction zs with
  | nil =>
    intro st st' a h _ hSl hB
    simp only [decLoop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨covSl_nil G _ hSl, hB⟩
  | cons z zs ih =>
    intro st st' a h hnd hSl hB
    simp only [decLoop] at h
    rcases h1 : decStep st z with ⟨s1, a1⟩
    rcases h2 : decLoop zs s1 with ⟨s2, a2⟩
    simp only [h1, h2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b1, b2, b3, _, _⟩ := decStep_spec st z s1 a1 h1
    have hg := decStep_gain st z s1 a1 h1
    have hB1 := decStep_B st z s1 a1 h1 hB
    have hnd' := List.nodup_cons.mp hnd
    have hSl1 : CovSl G s1 zs := by
      intro x hx
      have hx' : x ∉ st.sel := by
        rw [← b2]
        exact hx
      have e := hSl x hx'
      have eg := hg x
      rw [b3]
      by_cases hxz : x = z
      · have hxs : x ∉ zs := by
          rw [hxz]
          exact hnd'.1
        have hzs : z ∉ st.sel := by
          rw [← hxz]
          exact hx'
        have hmem : x ∈ z :: zs := by simp [hxz]
        rw [ite_eq_left hmem] at e
        rw [ite_eq_left ⟨hxz, hzs⟩] at eg
        rw [ite_eq_right hxs, eg]
        omega
      · rw [ite_eq_right (fun hc => hxz hc.1)] at eg
        by_cases hx2 : x ∈ zs
        · have hmem : x ∈ z :: zs := by simp [hx2]
          rw [ite_eq_left hmem] at e
          rw [ite_eq_left hx2, eg]
          exact e
        · have hmem : ¬ x ∈ z :: zs := by simp [hxz, hx2]
          rw [ite_eq_right hmem] at e
          rw [ite_eq_right hx2, eg]
          exact e
    exact ih s1 s2 a2 h2 hnd'.2 hSl1 hB1

/-- The number of undominated vertices of a closed neighbourhood when `w` leaves the undominated
set. -/
theorem card_filter_erase {V : Type*} [DecidableEq V] (A U : Finset V) (w : V) :
    (A.filter (fun x => x ∈ U.erase w)).card + (if w ∈ A ∧ w ∈ U then 1 else 0) =
      (A.filter (fun x => x ∈ U)).card := by
  by_cases h : w ∈ A ∧ w ∈ U
  · rw [ite_eq_left h]
    have hs : A.filter (fun x => x ∈ U.erase w) = (A.filter (fun x => x ∈ U)).erase w := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hs]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨h.1, h.2⟩)
  · rw [ite_eq_right h, add_zero]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro y hy
    rw [Finset.mem_erase]
    constructor
    · intro h'
      exact h'.2
    · intro hU
      refine ⟨?_, hU⟩
      intro hyw
      apply h
      rw [← hyw]
      exact ⟨hy, hU⟩

theorem wStep_inv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (st : CovState V) (w : V) (st' : CovState V) (a : ℕ)
    (h : wStep G st w = (st', a)) (hw : w ∈ st.und) (hL : CovL G st) (hB : CovBex none st) :
    st'.sel = st.sel ∧ st'.top = st.top ∧ (∀ x, x ∈ st'.und ↔ x ∈ st.und ∧ x ≠ w) ∧
      CovL G st' ∧ CovBex none st' := by
  obtain ⟨b1, b2, b3, _, _⟩ := wStep_spec G st w st' a h
  have hSl : CovSl G ({ st with und := st.und.erase w } : CovState V) (cn G w).toList := by
    intro z hz
    have hz' : z ∉ st.sel := hz
    have e := hL z hz'
    have hc := card_filter_erase (cn G z) st.und w
    show ((cn G z).filter (fun x => x ∈ st.und.erase w)).card +
      (if z ∈ (cn G w).toList then 1 else 0) ≤ st.gain z
    by_cases hzw : z ∈ cn G w
    · have hwz : w ∈ cn G z := (mem_cn_comm G z w).mp hzw
      have hm : z ∈ (cn G w).toList := Finset.mem_toList.mpr hzw
      rw [ite_eq_left hm]
      rw [ite_eq_left ⟨hwz, hw⟩] at hc
      omega
    · have hwz : w ∉ cn G z := fun h' => hzw ((mem_cn_comm G z w).mpr h')
      have hm : z ∉ (cn G w).toList := fun h' => hzw (Finset.mem_toList.mp h')
      rw [ite_eq_right hm]
      rw [ite_eq_right (fun h' => hwz h'.1)] at hc
      omega
  have hB0 : CovBex none ({ st with und := st.und.erase w } : CovState V) :=
    fun z hz hex h1 => hB z hz hex h1
  have key : CovL G st' ∧ CovBex none st' := by
    unfold wStep at h
    rcases hd : decLoop (cn G w).toList { st with und := st.und.erase w } with ⟨s1, a1⟩
    simp only [hd, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact decLoop_inv G _ _ s1 a1 hd (Finset.nodup_toList _) hSl hB0
  refine ⟨b2, b1, ?_, key.1, key.2⟩
  intro x
  rw [b3, Finset.mem_erase]
  exact and_comm

theorem wLoop_inv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (ws : List V) (st st' : CovState V) (a : ℕ), wLoop G ws st = (st', a) → ws.Nodup →
      (∀ w ∈ ws, w ∈ st.und) → CovL G st → CovBex none st →
      st'.sel = st.sel ∧ st'.top = st.top ∧ (∀ x, x ∈ st'.und ↔ x ∈ st.und ∧ x ∉ ws) ∧
        CovL G st' ∧ CovBex none st' := by
  intro ws
  induction ws with
  | nil =>
    intro st st' a h _ _ hL hB
    simp only [wLoop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, fun x => by simp, hL, hB⟩
  | cons w ws ih =>
    intro st st' a h hnd hsub hL hB
    simp only [wLoop] at h
    rcases h1 : wStep G st w with ⟨s1, a1⟩
    rcases h2 : wLoop G ws s1 with ⟨s2, a2⟩
    simp only [h1, h2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b1, b2, b3, b4, b5⟩ := wStep_inv G st w s1 a1 h1 (hsub w (by simp)) hL hB
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ ws, x ∈ s1.und := by
      intro x hx
      rw [b3 x]
      refine ⟨hsub x (List.mem_cons_of_mem _ hx), ?_⟩
      intro hxw
      apply hnd'.1
      rw [← hxw]
      exact hx
    obtain ⟨c1, c2, c3, c4, c5⟩ := ih s1 s2 a2 h2 hnd'.2 hsub' b4 b5
    refine ⟨c1.trans b1, c2.trans b2, fun x => ?_, c4, c5⟩
    rw [c3 x, b3 x]
    simp only [List.mem_cons]
    tauto

theorem selectVertex_inv {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) (sp st' : CovState V) (a : ℕ)
    (h : selectVertex G s sp = (st', a)) (hR : CovR G sp) (hL : CovL G sp)
    (hB : CovBex (some s) sp) :
    st'.sel = insert s sp.sel ∧ st'.top = sp.top ∧ CovR G st' ∧ CovL G st' ∧
      CovBex none st' := by
  unfold selectVertex at h
  rcases hw : wLoop G (newly G s sp.und) { sp with sel := insert s sp.sel } with ⟨s1, a1⟩
  simp only [hw, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hnd : (newly G s sp.und).Nodup := Finset.nodup_toList _
  have hmem : ∀ x, x ∈ newly G s sp.und ↔ x ∈ cn G s ∧ x ∈ sp.und := by
    intro x
    unfold newly
    rw [Finset.mem_toList, Finset.mem_filter]
  have hsub : ∀ w ∈ newly G s sp.und,
      w ∈ ({ sp with sel := insert s sp.sel } : CovState V).und :=
    fun w hw' => ((hmem w).mp hw').2
  have hL0 : CovL G ({ sp with sel := insert s sp.sel } : CovState V) := by
    intro z hz
    exact hL z (fun h' => hz (Finset.mem_insert_of_mem h'))
  have hB0 : CovBex none ({ sp with sel := insert s sp.sel } : CovState V) := by
    intro z hz _ h1
    have hz1 : z ∉ sp.sel := fun h' => hz (Finset.mem_insert_of_mem h')
    have hz2 : z ≠ s := by
      intro h'
      apply hz
      rw [h']
      exact Finset.mem_insert_self _ _
    exact hB z hz1 (fun h' => hz2 (Option.some.inj h').symm) h1
  obtain ⟨c1, c2, c3, c4, c5⟩ := wLoop_inv G _ _ _ _ hw hnd hsub hL0 hB0
  have c1' : s1.sel = insert s sp.sel := c1
  refine ⟨c1', c2, ?_, c4, c5⟩
  intro x
  have e1 : x ∈ s1.und ↔ x ∈ sp.und ∧ x ∉ newly G s sp.und := c3 x
  have e2 := hR x
  have e3 := hmem x
  have e4 : (x ∈ insert s sp.sel ∨ ∃ y ∈ insert s sp.sel, G.Adj y x) ↔
      ((x ∈ sp.sel ∨ ∃ y ∈ sp.sel, G.Adj y x) ∨ x ∈ cn G s) := by
    rw [mem_cn]
    simp only [Finset.mem_insert, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
  rw [c1', e1, e4, e3, e2]
  generalize (x ∈ sp.sel ∨ ∃ y ∈ sp.sel, G.Adj y x) = P
  generalize (x ∈ cn G s) = Q
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem coverRun_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (f : ℕ) (st : CovState V) (D : Finset V) (b : ℕ), coverRun G f st = (D, b) →
      CovR G st → CovL G st → CovBex none st → Fintype.card V < f + st.sel.card →
      IsDominating G D := by
  intro f
  induction f with
  | zero =>
    intro st D b h _ _ _ hc
    exfalso
    have := Finset.card_le_univ st.sel
    omega
  | succ f ih =>
    intro st D b h hR hL hB hc
    simp only [coverRun] at h
    by_cases hu : st.und = ∅
    · rw [ite_eq_left hu] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      unfold IsDominating
      intro v
      by_contra hv
      have hx := (hR v).mpr hv
      rw [hu] at hx
      simp at hx
    · rw [ite_eq_right hu] at h
      rcases hp : popNext (covPhi st + st.top + 1) st with ⟨o, sp, k⟩
      obtain ⟨a1, a2, a3, a4⟩ := popNext_inv _ st o sp k hp hB
      rw [hp] at h
      cases o with
      | none =>
        exfalso
        have hlt : covPhi st + st.top < covPhi st + st.top + 1 := Nat.lt_succ_self _
        have htop := popNext_none _ st sp k hp hlt
        obtain ⟨u, hu'⟩ := Finset.nonempty_iff_ne_empty.mpr hu
        have hus : u ∉ st.sel := fun hm => (hR u).mp hu' (Or.inl hm)
        have hcard : 1 ≤ ((cn G u).filter (fun x => x ∈ st.und)).card :=
          Finset.card_pos.mpr
            ⟨u, Finset.mem_filter.mpr ⟨(mem_cn G u u).mpr (Or.inl rfl), hu'⟩⟩
        have hg1 : 1 ≤ st.gain u := le_trans hcard (hL u hus)
        have hus' : u ∉ sp.sel := by
          rw [a2]
          exact hus
        have hb := a4 u hus' (fun h' => by cases h') (by rw [a1]; exact hg1)
        have h5 := hb.1
        rw [htop, a1] at h5
        omega
      | some s =>
        rcases hs : selectVertex G s sp with ⟨st', a⟩
        rcases hr : coverRun G f st' with ⟨D', b'⟩
        simp only [hs, hr, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        have hsn : s ∉ st.sel := (popNext_spec _ st (some s) sp k hp).2.2.2.1 s rfl
        have hsn' : s ∉ sp.sel := by
          rw [a2]
          exact hsn
        have hR' : CovR G sp := by
          intro x
          rw [a3, a2]
          exact hR x
        have hL' : CovL G sp := by
          intro z hz
          rw [a2] at hz
          have := hL z hz
          rw [a3, a1]
          exact this
        obtain ⟨d1, d2, d3, d4, d5⟩ := selectVertex_inv G s sp st' a hs hR' hL' a4
        have hcard : Fintype.card V < f + st'.sel.card := by
          rw [d1, Finset.card_insert_eq_ite, ite_eq_right hsn', a2]
          omega
        exact ih st' _ b' hr d3 d4 d5 hcard

/-- The initial state satisfies the invariants. -/
theorem covInit_R {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : CovR G (covInit G) := by
  intro x
  show x ∈ (Finset.univ : Finset V) ↔ ¬ (x ∈ (∅ : Finset V) ∨ ∃ y ∈ (∅ : Finset V), G.Adj y x)
  simp

theorem covInit_L {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : CovL G (covInit G) := by
  intro z _
  show ((cn G z).filter (fun x => x ∈ (Finset.univ : Finset V))).card ≤ G.degree z + 1
  calc ((cn G z).filter (fun x => x ∈ (Finset.univ : Finset V))).card ≤ (cn G z).card :=
        Finset.card_filter_le _ _
    _ ≤ G.degree z + 1 := cn_card_le G z

theorem covInit_B {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : CovBex none (covInit G) := by
  intro z _ _ _
  refine ⟨?_, ?_⟩
  · show G.degree z + 1 ≤ (Finset.univ : Finset V).sup (fun v => G.degree v + 1)
    exact Finset.le_sup (f := fun v => G.degree v + 1) (Finset.mem_univ z)
  · show z ∈ (Finset.univ : Finset V).toList.filter
      (fun v => decide (G.degree v + 1 = G.degree z + 1))
    exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ z), by simp⟩

/-- `maxCoverage` returns a dominating set. -/
theorem maxCoverage_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsDominating G (maxCoverage G).1 := by
  unfold maxCoverage
  rcases hr : coverRun G (Fintype.card V + 1) (covInit G) with ⟨D, b⟩
  simp only
  show IsDominating G (prune G D).1
  refine prune_dominating G D ?_
  refine coverRun_dominating G _ _ D b hr (covInit_R G) (covInit_L G) (covInit_B G) ?_
  show Fintype.card V < Fintype.card V + 1 + (∅ : Finset V).card
  rw [Finset.card_empty]
  omega

end Vega

/-!
# Furones as a Lean algorithm

This module defines the algorithm: `furonesAlg` runs the strategies that `Vega.Metered*` write as
programs that return a set (`reverseDelete` in its four modes, `closedDegree`, `maxCoverage`,
`lowDegreeWitness` and `mediumDegreeWitness`) and returns the smallest of the eight sets. The eight
sets are dominating sets by `Vega.Correct` and `Vega.CorrectMaxCoverage`.

The strategies that are not written here as programs that return a set (`c0` with the guided
family, the swap searches, the pendant and isolated cascade and `baker_tscc`) enter through
`ExtraSet`: a strategy given by a dominating set for each graph and a number of steps.
`furonesAlgWith` returns the smallest of the eight sets and of the sets of a list of such
strategies, and every statement below holds for every list.

Proved here, with no hypothesis:

* `furonesAlg_portfolio`, `furonesAlgWith_portfolio`: for every graph the output is the output of a
  portfolio, so it is a dominating set no larger than the set of each strategy;
* `furonesSteps_le`, `furonesSteps_bound`: the steps of the program are at most `95 n + 90 m + 3`,
  at most `95 (n + n ^ 2) + 3` on a graph on `n` vertices, from the step bounds of the strategies;
  `furonesStepsWith_bound` adds the steps of the extra strategies;
* `furones_polyOf`, `furonesWith_polyOf`: the algorithm is polynomial-time, from the hypothesis
  `FuronesRuns` (`FuronesRunsWith`) that a program whose metered steps are at most `T n` runs in `T`.
-/

namespace Vega

open Finset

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

/-- A bound `T n ≤ c (n + 1) ^ k` on the steps. -/
def IsPolyBound (T : ℕ → ℕ) : Prop := ∃ k c : ℕ, ∀ n, T n ≤ c * (n + 1) ^ k

/-- An algorithm is polynomial-time when it runs in `T` steps for a nondecreasing polynomial
bound `T`; `RunsIn A T` states that `A` takes at most `T n` steps on the graphs on `Fin n`. -/
def PolyOf {α : Type*} (RunsIn : α → (ℕ → ℕ) → Prop) (A : α) : Prop :=
  ∃ T : ℕ → ℕ, Monotone T ∧ IsPolyBound T ∧ RunsIn A T

open scoped Classical in
/-- The eight sets that the strategies of the model return. -/
noncomputable def furonesList {n : ℕ} (G : SimpleGraph (Fin n)) : List (Finset (Fin n)) :=
  [(reverseDelete G RDMode.input).1, (reverseDelete G RDMode.reverseInput).1,
    (reverseDelete G RDMode.highDegree).1, (reverseDelete G RDMode.lowDegree).1,
    (closedDegree G).1, (maxCoverage G).1,
    (lowDegreeWitness G).1, (mediumDegreeWitness G).1]

theorem furonesList_ne {n : ℕ} (G : SimpleGraph (Fin n)) : furonesList G ≠ [] := by
  unfold furonesList
  simp

open scoped Classical in
theorem furonesList_dominating {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ C ∈ furonesList G, IsDominating G C := by
  intro C hC
  unfold furonesList at hC
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hC
  rcases hC with h | h | h | h | h | h | h | h <;> rw [h]
  · exact reverseDelete_dominating G _
  · exact reverseDelete_dominating G _
  · exact reverseDelete_dominating G _
  · exact reverseDelete_dominating G _
  · exact closedDegree_dominating G
  · exact maxCoverage_dominating G
  · exact lowDegreeWitness_dominating G
  · exact mediumDegreeWitness_dominating G

/-- A nonempty list has a smallest member. -/
theorem exists_smallest {V : Type*} [DecidableEq V] (l : List (Finset V)) (h : l ≠ []) :
    ∃ S ∈ l, ∀ C ∈ l, S.card ≤ C.card := by
  classical
  have hne : l.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l h
    exact ⟨a, List.mem_toFinset.2 ha⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image l.toFinset Finset.card hne
  exact ⟨S, List.mem_toFinset.1 hS, fun C hC => hmin C (List.mem_toFinset.2 hC)⟩

/-- Furones: the smallest of the sets of the strategies. -/
noncomputable def furonesAlg : DSAlg := fun _ G =>
  Classical.choose (exists_smallest (furonesList G) (furonesList_ne G))

theorem furonesAlg_portfolio (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsPortfolioOutput G (furonesList G) (furonesAlg n G) := by
  have h := Classical.choose_spec (exists_smallest (furonesList G) (furonesList_ne G))
  exact ⟨h.1, furonesList_dominating G, h.2⟩

theorem furonesAlg_dominating (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsDominating G (furonesAlg n G) :=
  portfolio_dominating G (furonesList G) (furonesAlg n G) (furonesAlg_portfolio n G)

open scoped Classical in
/-- The steps of the program: the eight strategies. -/
noncomputable def furonesSteps {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (reverseDelete G RDMode.input).2 + (reverseDelete G RDMode.reverseInput).2 +
    (reverseDelete G RDMode.highDegree).2 + (reverseDelete G RDMode.lowDegree).2 +
    (closedDegree G).2 + (maxCoverage G).2 + (lowDegreeWitness G).2 +
    (mediumDegreeWitness G).2

open scoped Classical in
/-- The steps of Furones are at most `95 n + 90 m + 3`. -/
theorem furonesSteps_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesSteps G ≤ 95 * n + 90 * G.edgeFinset.card + 3 := by
  have h1 := reverseDelete_steps_le G RDMode.input
  have h2 := reverseDelete_steps_le G RDMode.reverseInput
  have h3 := reverseDelete_steps_le G RDMode.highDegree
  have h4 := reverseDelete_steps_le G RDMode.lowDegree
  have h5 := closedDegree_steps_le G
  have h6 := maxCoverage_steps_le G
  have h7 := lowDegreeWitness_steps_le G
  have h8 := mediumDegreeWitness_steps_le G
  rw [Fintype.card_fin] at h1 h2 h3 h4 h5 h6 h7 h8
  unfold furonesSteps
  omega

open scoped Classical in
/-- The steps of Furones on a graph on `n` vertices are at most `95 (n + n ^ 2) + 3`. -/
theorem furonesSteps_bound {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesSteps G ≤ 95 * (n + n * n) + 3 := by
  have h1 := furonesSteps_le G
  have h2 := edgeFinset_card_le G
  omega

/-- A bound `a (n + n ^ 2) + b` is a nondecreasing polynomial bound. -/
theorem isPolyBound_affine (a b : ℕ) : IsPolyBound (fun n => a * (n + n * n) + b) := by
  refine ⟨2, a + b, fun n => ?_⟩
  show a * (n + n * n) + b ≤ (a + b) * (n + 1) ^ 2
  have h1 : a * (n + n * n) ≤ a * (n + 1) ^ 2 := Nat.mul_le_mul_left a (by nlinarith)
  have h2 : b ≤ b * (n + 1) ^ 2 := Nat.le_mul_of_pos_right b (by positivity)
  calc a * (n + n * n) + b ≤ a * (n + 1) ^ 2 + b * (n + 1) ^ 2 := Nat.add_le_add h1 h2
    _ = (a + b) * (n + 1) ^ 2 := by ring

theorem monotone_affine (a b : ℕ) : Monotone (fun n : ℕ => a * (n + n * n) + b) := by
  intro x y hxy
  show a * (x + x * x) + b ≤ a * (y + y * y) + b
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left a (Nat.add_le_add hxy (Nat.mul_le_mul hxy hxy))) b

open scoped Classical in
/-- Cited (model of running time): the program `furonesAlg`, whose metered steps are
`furonesSteps`, runs in `T` when `furonesSteps G ≤ T n` on every graph on `n` vertices. -/
def FuronesRuns (RunsIn : DSAlg → (ℕ → ℕ) → Prop) : Prop :=
  ∀ T : ℕ → ℕ, (∀ (n : ℕ) (G : SimpleGraph (Fin n)), furonesSteps G ≤ T n) →
    RunsIn furonesAlg T

/-- Furones is polynomial-time. -/
theorem furones_polyOf (RunsIn : DSAlg → (ℕ → ℕ) → Prop) (h : FuronesRuns RunsIn) :
    PolyOf RunsIn furonesAlg :=
  ⟨fun n => 95 * (n + n * n) + 3, monotone_affine 95 3, isPolyBound_affine 95 3,
    h _ (fun n G => furonesSteps_bound G)⟩

/-- A strategy of the portfolio given by what is proved of it: a dominating set and a number of
steps for each graph. The strategies `c0` with the guided family, the swap searches, the cascade
and `baker_tscc` enter the model in this form. -/
structure ExtraSet where
  out : ∀ n : ℕ, SimpleGraph (Fin n) → Finset (Fin n)
  steps : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ
  dom : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDominating G (out n G)

open scoped Classical in
/-- The sets of the eight strategies and of the extra strategies. -/
noncomputable def furonesListWith (ex : List ExtraSet) {n : ℕ} (G : SimpleGraph (Fin n)) :
    List (Finset (Fin n)) :=
  furonesList G ++ ex.map (fun E => E.out n G)

theorem furonesListWith_ne (ex : List ExtraSet) {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesListWith ex G ≠ [] := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (furonesList_ne G)
  exact List.ne_nil_of_mem (List.mem_append.mpr (Or.inl ha))

theorem furonesListWith_dominating (ex : List ExtraSet) {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ C ∈ furonesListWith ex G, IsDominating G C := by
  intro C hC
  unfold furonesListWith at hC
  rcases List.mem_append.mp hC with h | h
  · exact furonesList_dominating G C h
  · obtain ⟨E, _, hE⟩ := List.mem_map.mp h
    rw [← hE]
    exact E.dom n G

/-- Furones with the extra strategies: the smallest of the sets of the eight strategies and of the
extra strategies. -/
noncomputable def furonesAlgWith (ex : List ExtraSet) : DSAlg := fun _ G =>
  Classical.choose (exists_smallest (furonesListWith ex G) (furonesListWith_ne ex G))

theorem furonesAlgWith_portfolio (ex : List ExtraSet) (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsPortfolioOutput G (furonesListWith ex G) (furonesAlgWith ex n G) := by
  have h := Classical.choose_spec
    (exists_smallest (furonesListWith ex G) (furonesListWith_ne ex G))
  exact ⟨h.1, furonesListWith_dominating ex G, h.2⟩

theorem furonesAlgWith_dominating (ex : List ExtraSet) (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsDominating G (furonesAlgWith ex n G) :=
  portfolio_dominating G (furonesListWith ex G) (furonesAlgWith ex n G)
    (furonesAlgWith_portfolio ex n G)

theorem extraSteps_sum_le (n : ℕ) (G : SimpleGraph (Fin n)) (B : ℕ) :
    ∀ ex : List ExtraSet, (∀ E ∈ ex, E.steps n G ≤ B) →
      (ex.map (fun E => E.steps n G)).sum ≤ ex.length * B := by
  intro ex
  induction ex with
  | nil =>
    intro _
    simp
  | cons E ex ih =>
    intro h
    have h1 : E.steps n G ≤ B := h E (by simp)
    have h2 := ih (fun F hF => h F (List.mem_cons_of_mem _ hF))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h3 : (ex.length + 1) * B = ex.length * B + B := by ring
    omega

open scoped Classical in
/-- The steps of the program with the extra strategies. -/
noncomputable def furonesStepsWith (ex : List ExtraSet) {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  furonesSteps G + (ex.map (fun E => E.steps n G)).sum

open scoped Classical in
/-- If each extra strategy takes at most `c (n + n ^ 2) + d` steps, the program takes at most
`(95 + s c)(n + n ^ 2) + 3 + s d` steps, for `s` extra strategies. -/
theorem furonesStepsWith_bound (ex : List ExtraSet) (c d : ℕ)
    (hex : ∀ E ∈ ex, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), E.steps n G ≤ c * (n + n * n) + d)
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesStepsWith ex G ≤ (95 + ex.length * c) * (n + n * n) + (3 + ex.length * d) := by
  have h1 := furonesSteps_bound G
  have h2 := extraSteps_sum_le n G (c * (n + n * n) + d) ex (fun E hE => hex E hE n G)
  unfold furonesStepsWith
  calc furonesSteps G + (ex.map (fun E => E.steps n G)).sum
      ≤ (95 * (n + n * n) + 3) + ex.length * (c * (n + n * n) + d) := Nat.add_le_add h1 h2
    _ = (95 + ex.length * c) * (n + n * n) + (3 + ex.length * d) := by ring

open scoped Classical in
/-- Cited (model of running time), with the extra strategies. -/
def FuronesRunsWith (ex : List ExtraSet) (RunsIn : DSAlg → (ℕ → ℕ) → Prop) : Prop :=
  ∀ T : ℕ → ℕ, (∀ (n : ℕ) (G : SimpleGraph (Fin n)), furonesStepsWith ex G ≤ T n) →
    RunsIn (furonesAlgWith ex) T

/-- Furones with the extra strategies is polynomial-time when each of them takes polynomially many
steps. -/
theorem furonesWith_polyOf (RunsIn : DSAlg → (ℕ → ℕ) → Prop) (ex : List ExtraSet) (c d : ℕ)
    (hex : ∀ E ∈ ex, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), E.steps n G ≤ c * (n + n * n) + d)
    (h : FuronesRunsWith ex RunsIn) : PolyOf RunsIn (furonesAlgWith ex) :=
  ⟨fun n => (95 + ex.length * c) * (n + n * n) + (3 + ex.length * d),
    monotone_affine _ _, isPolyBound_affine _ _,
    h _ (fun n G => furonesStepsWith_bound ex c d hex G)⟩

end Vega

/-!
## The statements compared by the comparator

Each theorem below restates, with explicit binders, a theorem of the modules above; the label
named in its comment is the statement of the paper (`doc/paper.tex`) that it formalizes.
-/

namespace Vega

open Finset

/-- The reduction supplies a feedback vertex set, a rooted representation of its complement,
and the marks for adjacency to the modulator. A graph and modulator determine the latter two
objects by a forest traversal and an adjacency scan. -/
structure ForestGapInstance where
  problem : GapDSInstance
  X : Finset (Fin problem.n)
  forest : RF (Fin problem.n)
  near : Fin problem.n → Bool
  rooted : IsRooted problem.graph X forest
  near_correct : ∀ v, near v = true ↔ ∃ x ∈ X, problem.graph.Adj x v

/-- The decision rule uses the size of the whole-modulator trial of c0. -/
def c0GapDecide (p : ForestGapInstance) : Bool :=
  match (agg p.near p.forest).2.2.1 with
  | some cost => decide (p.X.card + cost ≤ 2 * p.problem.budget)
  | none => false

theorem c0GapDecide_correct (p : ForestGapInstance) :
    (p.problem.Yes → p.X.card ≤ p.problem.budget → c0GapDecide p = true) ∧
      (p.problem.No → c0GapDecide p = false) := by
  obtain ⟨cost, hcost, ⟨D, hD, hDcard⟩, hmin⟩ :=
    dp_minimum p.problem.graph p.X p.X p.forest p.near p.rooted p.near_correct
  constructor
  · rintro ⟨C, hC, hcard⟩ hX
    have hle := hmin _ (forestPart_all_of_dominating _ _ _ hC)
    have hsub : (C \ p.X).card ≤ C.card := Finset.card_le_card Finset.sdiff_subset
    have haccept : p.X.card + cost ≤ 2 * p.problem.budget := by omega
    simpa [c0GapDecide, hcost] using haccept
  · intro hNo
    have hdom : IsDominating p.problem.graph (p.X ∪ D) := by
      intro v
      by_cases hv : v ∈ p.X
      · exact Or.inl (mem_union_left _ hv)
      by_cases hnear : ∃ x ∈ p.X, p.problem.graph.Adj x v
      · obtain ⟨x, hx, hadj⟩ := hnear
        exact Or.inr ⟨x, mem_union_left _ hx, hadj⟩
      · rcases hD.1.2 v hv (fun x hx hadj => hnear ⟨x, hx, hadj⟩) with hd | ⟨x, hx, hadj⟩
        · exact Or.inl (mem_union_right _ hd)
        · exact Or.inr ⟨x, mem_union_right _ hx, hadj⟩
    have hlarge := hNo _ hdom
    have hcard : (p.X ∪ D).card ≤ p.X.card + D.card := Finset.card_union_le _ _
    have hreject : ¬ p.X.card + cost ≤ 2 * p.problem.budget := by omega
    simpa [c0GapDecide, hcost] using hreject

/-- One whole-modulator trial makes at most this many recursive DP calls. -/
theorem c0GapDecide_calls (p : ForestGapInstance) :
    p.forest.calls ≤ 2 * p.problem.n + 1 := by
  rw [dp_calls _ _ _ p.rooted]
  have h := Finset.card_le_univ p.forest.verts
  rw [Fintype.card_fin] at h
  omega

abbrev ForestGapReduction := GapDSInstance → ForestGapInstance

/-- The open condition preserves the gap from `GapDSHard` and supplies a modulator
within the new YES budget. This is the bound used by `c0GapDecide_correct`. -/
def ForestGapCondition (PolyTimeReduction : ForestGapReduction → Prop) : Prop :=
  ∃ R, PolyTimeReduction R ∧ ∀ p,
    (p.Yes → (R p).problem.Yes ∧ (R p).X.card ≤ (R p).problem.budget) ∧
    (p.No → (R p).problem.No)

/-- The running-time model is closed under composing a reduction with the metered DP
and the budget comparison. -/
def C0GapCompose (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) : Prop :=
  ∀ R, PolyTimeReduction R → PolyTime (fun p => c0GapDecide (R p))

/-- Theorem thm-main. The forest gap reduction condition implies P = NP. -/
theorem thm_main (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (hard : GapDSHard PolyTime PEqNP)
    (compose : C0GapCompose PolyTimeReduction PolyTime)
    (condition : ForestGapCondition PolyTimeReduction) : PEqNP := by
  obtain ⟨R, hR, hgap⟩ := condition
  refine hard ⟨fun p => c0GapDecide (R p), compose R hR, fun p => ⟨?_, ?_⟩⟩
  · intro hYes
    obtain ⟨hy, hx⟩ := (hgap p).1 hYes
    exact (c0GapDecide_correct (R p)).1 hy hx
  · intro hNo
    exact (c0GapDecide_correct (R p)).2 ((hgap p).2 hNo)


/-! ## The same condition with a general factor -/

/-- The decision rule with a factor `c`: accept exactly when the whole-modulator trial of c0 has
at most `c` times the budget. -/
def c0FactorDecide (c : ℕ) (p : ForestGapInstance) : Bool :=
  match (agg p.near p.forest).2.2.1 with
  | some cost => decide (p.X.card + cost ≤ c * p.problem.budget)
  | none => false

theorem c0FactorDecide_correct (c : ℕ) (p : ForestGapInstance) :
    (p.problem.Yes → p.X.card + p.problem.budget ≤ c * p.problem.budget →
        c0FactorDecide c p = true) ∧
      (p.problem.NoFactor c → c0FactorDecide c p = false) := by
  obtain ⟨cost, hcost, ⟨D, hD, hDcard⟩, hmin⟩ :=
    dp_minimum p.problem.graph p.X p.X p.forest p.near p.rooted p.near_correct
  constructor
  · rintro ⟨C, hC, hcard⟩ hX
    have hle := hmin _ (forestPart_all_of_dominating _ _ _ hC)
    have hsub : (C \ p.X).card ≤ C.card := Finset.card_le_card Finset.sdiff_subset
    have haccept : p.X.card + cost ≤ c * p.problem.budget := by
      generalize c * p.problem.budget = M at hX ⊢
      omega
    simpa [c0FactorDecide, hcost] using haccept
  · intro hNo
    have hdom : IsDominating p.problem.graph (p.X ∪ D) := by
      intro v
      by_cases hv : v ∈ p.X
      · exact Or.inl (mem_union_left _ hv)
      by_cases hnear : ∃ x ∈ p.X, p.problem.graph.Adj x v
      · obtain ⟨x, hx, hadj⟩ := hnear
        exact Or.inr ⟨x, mem_union_left _ hx, hadj⟩
      · rcases hD.1.2 v hv (fun x hx hadj => hnear ⟨x, hx, hadj⟩) with hd | ⟨x, hx, hadj⟩
        · exact Or.inl (mem_union_right _ hd)
        · exact Or.inr ⟨x, mem_union_right _ hx, hadj⟩
    have hlarge := hNo _ hdom
    have hcard : (p.X ∪ D).card ≤ p.X.card + D.card := Finset.card_union_le _ _
    have hreject : ¬ p.X.card + cost ≤ c * p.problem.budget := by
      generalize c * p.problem.budget = M at hlarge ⊢
      omega
    simpa [c0FactorDecide, hcost] using hreject

/-- The open condition with a factor `c`: the reduction preserves the gap with factor `c` and
supplies, on YES instances, a modulator `X` with `|X| + b ≤ c b` for the new budget `b`. -/
def ForestGapConditionFactor (c : ℕ) (PolyTimeReduction : ForestGapReduction → Prop) : Prop :=
  ∃ R, PolyTimeReduction R ∧ ∀ p : GapDSInstance,
    (p.Yes → (R p).problem.Yes ∧
      (R p).X.card + (R p).problem.budget ≤ c * (R p).problem.budget) ∧
    (p.NoFactor c → (R p).problem.NoFactor c)

/-- The running-time model is closed under composing a reduction with the rule
`c0FactorDecide`. -/
def C0FactorCompose (c : ℕ) (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) : Prop :=
  ∀ R, PolyTimeReduction R → PolyTime (fun p => c0FactorDecide c (R p))

/-- Theorem thm-main with a general factor `c`. The forest gap reduction condition with factor
`c` implies P = NP. -/
theorem thm_main_factor (c : ℕ) (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (hard : GapDSHardFactor PolyTime PEqNP c)
    (compose : C0FactorCompose c PolyTimeReduction PolyTime)
    (condition : ForestGapConditionFactor c PolyTimeReduction) : PEqNP := by
  obtain ⟨R, hR, hgap⟩ := condition
  refine hard ⟨fun p => c0FactorDecide c (R p), compose R hR, fun p => ⟨?_, ?_⟩⟩
  · intro hYes
    obtain ⟨hy, hx⟩ := (hgap p).1 hYes
    exact (c0FactorDecide_correct c (R p)).1 hy hx
  · intro hNo
    exact (c0FactorDecide_correct c (R p)).2 ((hgap p).2 hNo)


/-! ## A real factor on a class of instances -/

/-- The decision rule with a real factor `ρ`: accept exactly when the whole-modulator trial of
c0 has at most `⌊ρ b⌋` vertices. -/
noncomputable def c0RealDecide (ρ : ℝ) (p : ForestGapInstance) : Bool :=
  match (agg p.near p.forest).2.2.1 with
  | some cost => decide (p.X.card + cost ≤ ⌊ρ * (p.problem.budget : ℝ)⌋₊)
  | none => false

theorem c0RealDecide_correct (ρ : ℝ) (hρ : 0 ≤ ρ) (p : ForestGapInstance) :
    (p.problem.Yes → (p.X.card : ℝ) + (p.problem.budget : ℝ) ≤ ρ * (p.problem.budget : ℝ) →
        c0RealDecide ρ p = true) ∧
      (p.problem.NoReal ρ → c0RealDecide ρ p = false) := by
  obtain ⟨cost, hcost, ⟨D, hD, hDcard⟩, hmin⟩ :=
    dp_minimum p.problem.graph p.X p.X p.forest p.near p.rooted p.near_correct
  constructor
  · rintro ⟨C, hC, hcard⟩ hX
    have hle := hmin _ (forestPart_all_of_dominating _ _ _ hC)
    have hsub : (C \ p.X).card ≤ C.card := Finset.card_le_card Finset.sdiff_subset
    have hnat : p.X.card + cost ≤ p.X.card + p.problem.budget := by omega
    have hcast : ((p.X.card + cost : ℕ) : ℝ) ≤ ((p.X.card + p.problem.budget : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    have haccept : p.X.card + cost ≤ ⌊ρ * (p.problem.budget : ℝ)⌋₊ := by
      apply Nat.le_floor
      push_cast at hcast ⊢
      linarith
    simpa [c0RealDecide, hcost] using haccept
  · intro hNo
    have hdom : IsDominating p.problem.graph (p.X ∪ D) := by
      intro v
      by_cases hv : v ∈ p.X
      · exact Or.inl (mem_union_left _ hv)
      by_cases hnear : ∃ x ∈ p.X, p.problem.graph.Adj x v
      · obtain ⟨x, hx, hadj⟩ := hnear
        exact Or.inr ⟨x, mem_union_left _ hx, hadj⟩
      · rcases hD.1.2 v hv (fun x hx hadj => hnear ⟨x, hx, hadj⟩) with hd | ⟨x, hx, hadj⟩
        · exact Or.inl (mem_union_right _ hd)
        · exact Or.inr ⟨x, mem_union_right _ hx, hadj⟩
    have hlarge := hNo _ hdom
    have hcard : (p.X ∪ D).card ≤ p.X.card + D.card := Finset.card_union_le _ _
    have hnat : (p.X ∪ D).card ≤ p.X.card + cost := by omega
    have hreject : ¬ p.X.card + cost ≤ ⌊ρ * (p.problem.budget : ℝ)⌋₊ := by
      intro h
      have h1 : ((p.X.card + cost : ℕ) : ℝ) ≤ ρ * (p.problem.budget : ℝ) :=
        le_trans (Nat.cast_le.mpr h)
          (Nat.floor_le (mul_nonneg hρ (Nat.cast_nonneg p.problem.budget)))
      have h2 : (((p.X ∪ D).card : ℕ) : ℝ) ≤ ((p.X.card + cost : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      linarith
    simpa [c0RealDecide, hcost] using hreject

/-- The open condition with a real factor `ρ` on a class `S` of instances: on the instances of
`S` the reduction preserves the gap with factor `ρ` and supplies, on YES instances, a modulator
`X` with `|X| + b ≤ ρ b` for the new budget `b`. -/
def ForestGapConditionOn (S : GapDSInstance → Prop) (ρ : ℝ)
    (PolyTimeReduction : ForestGapReduction → Prop) : Prop :=
  ∃ R, PolyTimeReduction R ∧ ∀ p : GapDSInstance, S p →
    (p.Yes → (R p).problem.Yes ∧
      ((R p).X.card : ℝ) + ((R p).problem.budget : ℝ) ≤ ρ * ((R p).problem.budget : ℝ)) ∧
    (p.NoReal ρ → (R p).problem.NoReal ρ)

/-- The running-time model is closed under composing a reduction with the rule
`c0RealDecide`. -/
def C0RealCompose (ρ : ℝ) (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) : Prop :=
  ∀ R, PolyTimeReduction R → PolyTime (fun p => c0RealDecide ρ (R p))

/-- Theorem thm-main with a real factor `ρ ≥ 0` on a class `S` of instances. -/
theorem thm_main_real (S : GapDSInstance → Prop) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (PolyTimeReduction : ForestGapReduction → Prop) (PolyTime : GapDSDecider → Prop)
    (PEqNP : Prop) (hard : GapDSHardOn PolyTime PEqNP S ρ)
    (compose : C0RealCompose ρ PolyTimeReduction PolyTime)
    (condition : ForestGapConditionOn S ρ PolyTimeReduction) : PEqNP := by
  obtain ⟨R, hR, hgap⟩ := condition
  refine hard ⟨fun p => c0RealDecide ρ (R p), compose R hR, fun p hS => ⟨?_, ?_⟩⟩
  · intro hYes
    obtain ⟨hy, hx⟩ := (hgap p hS).1 hYes
    exact (c0RealDecide_correct ρ hρ (R p)).1 hy hx
  · intro hNo
    exact (c0RealDecide_correct ρ hρ (R p)).2 ((hgap p hS).2 hNo)

/-- Theorem thm-main on graphs of maximum degree `B` with the factor `ln B - K ln ln B` of the
cited hardness `ChlebikDegreeHard`: for the constants `K`, `B₀` of that result and every
`B ≥ B₀` with a non-negative factor, the forest gap reduction condition on the instances of
maximum degree at most `B` implies P = NP. -/
theorem thm_main_log (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) (PEqNP : Prop)
    (cited : ChlebikDegreeHard PolyTime PEqNP) :
    ∃ (K : ℝ) (B₀ : ℕ), 0 < K ∧ ∀ B : ℕ, B₀ ≤ B →
      0 ≤ Real.log (B : ℝ) - K * Real.log (Real.log (B : ℝ)) →
      C0RealCompose (Real.log (B : ℝ) - K * Real.log (Real.log (B : ℝ)))
        PolyTimeReduction PolyTime →
      ForestGapConditionOn
        (fun (p : GapDSInstance) => ∀ (x : Fin p.n) (T : Finset (Fin p.n)),
          (∀ v ∈ T, p.graph.Adj v x) → T.card ≤ B)
        (Real.log (B : ℝ) - K * Real.log (Real.log (B : ℝ))) PolyTimeReduction → PEqNP := by
  obtain ⟨K, B₀, hK, -, h⟩ := cited
  exact ⟨K, B₀, hK, fun (B : ℕ) hB hρ compose condition =>
    thm_main_real _ _ hρ PolyTimeReduction PolyTime PEqNP (h B hB) compose condition⟩

end Vega

/-!
# The gap problem for monotone formulas with at most four occurrences per variable

A monotone CNF formula in which every variable occurs in at most four clauses is an instance of
4-Set Cover (the variables are the sets, the clauses are the elements). The decision rule
`approxGapDecide` runs an algorithm and accepts exactly when its set of true variables satisfies
the formula and has at most twice the budget. With the cited algorithm `FurerYu4` (ratio
`1.5208 < 2`):

* `approxGapDecide_correct`: the rule accepts every YES instance (some satisfying set has at most
  `b` true variables) and rejects every NO instance (every satisfying set has more than `2 b`);
* `gap_maxOcc4_decidable`: from `FurerYu4` and the hypothesis that the rule is polynomial-time
  when the algorithm is, the gap problem on these formulas has a polynomial-time decider.

For graphs, `dsFormula` is the formula `φ_G` (one variable per vertex, one clause `N[v]` per
vertex); its satisfying sets are the dominating sets (`dsFormula_satisfies_iff`), and when every
vertex has at most `d` neighbours (`MaxDegreeLe`) each variable occurs in at most `d + 1` clauses
(`dsFormula_maxOcc`). Hence:

* `approxGapDecide_correct_of`: the rule is correct for every ratio `r / 10000 ≤ 2`;
* `dsApproxDecide_correct`, `gapDS_maxDegree_decidable`: on graphs of maximum degree at most `d`
  the Dominating Set gap problem (`γ(G) ≤ b` versus `γ(G) > 2 b`) has a polynomial-time decider
  from an algorithm of ratio at most 2 for `(d + 1)`-Set Cover;
* `gapDS_maxDegree3_decidable`, `gapDS_maxDegree4_decidable`, `gapDS_maxDegree5_decidable`: the
  cases `d = 3, 4, 5` (in particular 3-, 4- and 5-regular graphs, triangle-free or not) from
  `FurerYu4`, `FurerYu5` and `FurerYu6`.

These statements concern the gap only. Deciding `γ(G) ≤ b` exactly remains NP-hard on planar
graphs of maximum degree 3 [Garey and Johnson, *Computers and Intractability*, 1979].
-/

namespace Vega

/-- Run the algorithm and accept exactly when its set satisfies the formula and has at most twice
the budget of true variables. -/
def approxGapDecide (A : MonoAlg) (p : MonoGapInstance) : Bool :=
  decide (p.formula.Satisfies (A p.formula)) && decide ((A p.formula).card ≤ 2 * p.budget)

/-- An algorithm with ratio `1.5208` on the formulas with at most four occurrences per variable
gives a rule that accepts every YES instance and rejects every NO instance. -/
theorem approxGapDecide_correct (A : MonoAlg)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc 4 → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ 15208 * S.card)
    (p : MonoGapInstance) (hp : p.formula.MaxOcc 4) :
    (p.Yes → approxGapDecide A p = true) ∧ (p.No → approxGapDecide A p = false) := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    obtain ⟨hsat, hratio⟩ := hA p.formula hp S hS
    have hle : (A p.formula).card ≤ 2 * p.budget := by omega
    simp only [approxGapDecide, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hsat, hle⟩
  · intro hNo
    cases h : approxGapDecide A p with
    | false => rfl
    | true =>
      simp only [approxGapDecide, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hsat, hle⟩ := h
      have hlt := hNo _ hsat
      omega

/-- Theorem. With the cited algorithm of Fürer and Yu, the gap problem for monotone formulas in
which every variable occurs in at most four clauses has a polynomial-time decider. -/
theorem gap_maxOcc4_decidable (PolyTimeAlg : MonoAlg → Prop) (PolyTime : MonoGapDecider → Prop)
    (cited : FurerYu4 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (approxGapDecide A)) :
    ∃ D : MonoGapDecider, PolyTime D ∧ ∀ p : MonoGapInstance, p.formula.MaxOcc 4 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  obtain ⟨A, hA, hratio⟩ := cited
  exact ⟨approxGapDecide A, compose A hA, fun p hp => approxGapDecide_correct A hratio p hp⟩

/-- The rule accepts every YES instance and rejects every NO instance on the formulas with at
most `k` occurrences per variable, for every algorithm of ratio `r / 10000 ≤ 2` on them. -/
theorem approxGapDecide_correct_of (A : MonoAlg) (k r : ℕ) (hr : r ≤ 20000)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc k → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ r * S.card)
    (p : MonoGapInstance) (hp : p.formula.MaxOcc k) :
    (p.Yes → approxGapDecide A p = true) ∧ (p.No → approxGapDecide A p = false) := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    obtain ⟨hsat, hratio⟩ := hA p.formula hp S hS
    have hmul : r * S.card ≤ 20000 * p.budget := Nat.mul_le_mul hr hcard
    have h1 : (A p.formula).card * 10000 ≤ 20000 * p.budget := le_trans hratio hmul
    have hle : (A p.formula).card ≤ 2 * p.budget := by omega
    simp only [approxGapDecide, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hsat, hle⟩
  · intro hNo
    cases h : approxGapDecide A p with
    | false => rfl
    | true =>
      simp only [approxGapDecide, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hsat, hle⟩ := h
      have hlt := hNo _ hsat
      omega

/-- Every vertex of the graph of the gap instance has at most `d` neighbours. -/
def MaxDegreeLe (p : GapDSInstance) (d : ℕ) : Prop :=
  ∀ (x : Fin p.n) (T : Finset (Fin p.n)), (∀ v ∈ T, p.graph.Adj v x) → T.card ≤ d

/-- The formula `φ_G` of a Dominating Set gap instance: one variable for each vertex and, for
each vertex `v`, the clause made of the variables of the closed neighbourhood `N[v]`. -/
def dsFormula (p : GapDSInstance) [DecidableRel p.graph.Adj] : MonotoneCNF where
  nvars := p.n
  clauses := (List.finRange p.n).map
    (fun (v : Fin p.n) => insert v (Finset.univ.filter (fun (u : Fin p.n) => p.graph.Adj v u)))

/-- The sets of true variables that satisfy `φ_G` are the dominating sets of `G`. -/
theorem dsFormula_satisfies_iff (p : GapDSInstance) [DecidableRel p.graph.Adj]
    (S : Finset (Fin p.n)) : (dsFormula p).Satisfies S ↔ IsDominating p.graph S := by
  constructor
  · intro h v
    obtain ⟨u, hu⟩ := h _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and] at hu
    rcases hu with ⟨rfl | hadj, huS⟩
    · exact Or.inl huS
    · exact Or.inr ⟨u, huS, hadj.symm⟩
  · intro h c hc
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
    rcases h v with hv | ⟨u, huS, hadj⟩
    · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hv⟩⟩
    · exact ⟨u, Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩), huS⟩⟩

/-- When every vertex has at most `d` neighbours, every variable of `φ_G` occurs in at most
`d + 1` clauses: the variable of `x` occurs in the clause of `v` exactly when `v ∈ N[x]`. -/
theorem dsFormula_maxOcc (p : GapDSInstance) [DecidableRel p.graph.Adj] (d : ℕ)
    (hdeg : MaxDegreeLe p d) : (dsFormula p).MaxOcc (d + 1) := by
  intro x
  have hT : (Finset.univ.filter (fun (v : Fin p.n) => p.graph.Adj v x)).card ≤ d :=
    hdeg x _ (fun (v : Fin p.n)
      (hv : v ∈ Finset.univ.filter (fun (w : Fin p.n) => p.graph.Adj w x)) =>
        (Finset.mem_filter.mp hv).2)
  show List.countP (fun (c : Finset (Fin p.n)) => decide (x ∈ c))
      ((List.finRange p.n).map (fun (v : Fin p.n) =>
        insert v (Finset.univ.filter (fun (u : Fin p.n) => p.graph.Adj v u)))) ≤ d + 1
  rw [List.countP_map, List.countP_eq_length_filter]
  set L : List (Fin p.n) := (List.finRange p.n).filter
    ((fun (c : Finset (Fin p.n)) => decide (x ∈ c)) ∘ (fun (v : Fin p.n) =>
      insert v (Finset.univ.filter (fun (u : Fin p.n) => p.graph.Adj v u)))) with hL
  have hnd : L.Nodup := by
    rw [hL]
    exact (List.nodup_finRange p.n).filter _
  have hsub : L.toFinset ⊆ insert x (Finset.univ.filter (fun (v : Fin p.n) => p.graph.Adj v x)) := by
    intro v hv
    simp only [hL, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Function.comp_apply, decide_eq_true_eq, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ] at hv
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (insert x (Finset.univ.filter (fun (v : Fin p.n) => p.graph.Adj v x))).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun (v : Fin p.n) => p.graph.Adj v x)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ d + 1 := Nat.add_le_add_right hT 1

/-- The gap instance of Min-Ones Monotone SAT of a Dominating Set gap instance: `φ_G` with the
same budget. -/
def dsGap (p : GapDSInstance) [DecidableRel p.graph.Adj] : MonoGapInstance :=
  ⟨dsFormula p, p.budget⟩

theorem dsGap_yes_iff (p : GapDSInstance) [DecidableRel p.graph.Adj] :
    (dsGap p).Yes ↔ p.Yes := by
  constructor
  · rintro ⟨S, hS, hc⟩
    exact ⟨S, (dsFormula_satisfies_iff p S).1 hS, hc⟩
  · rintro ⟨C, hC, hc⟩
    exact ⟨C, (dsFormula_satisfies_iff p C).2 hC, hc⟩

theorem dsGap_no_iff (p : GapDSInstance) [DecidableRel p.graph.Adj] :
    (dsGap p).No ↔ p.No := by
  constructor
  · intro h C hC
    exact h C ((dsFormula_satisfies_iff p C).2 hC)
  · intro h S hS
    exact h S ((dsFormula_satisfies_iff p S).1 hS)

open scoped Classical in
/-- For a Dominating Set gap instance: build `φ_G` and run the rule `approxGapDecide`. -/
noncomputable def dsApproxDecide (A : MonoAlg) (p : GapDSInstance) : Bool :=
  approxGapDecide A (dsGap p)

open scoped Classical in
/-- On graphs in which every vertex has at most `d` neighbours, an algorithm of ratio
`r / 10000 ≤ 2` on the formulas with at most `d + 1` occurrences per variable gives a rule that
accepts every YES instance and rejects every NO instance of the Dominating Set gap problem. -/
theorem dsApproxDecide_correct (A : MonoAlg) (d r : ℕ) (hr : r ≤ 20000)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc (d + 1) → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ r * S.card)
    (p : GapDSInstance) (hdeg : MaxDegreeLe p d) :
    (p.Yes → dsApproxDecide A p = true) ∧ (p.No → dsApproxDecide A p = false) := by
  have h := approxGapDecide_correct_of A (d + 1) r hr hA (dsGap p) (dsFormula_maxOcc p d hdeg)
  exact ⟨fun hy => h.1 ((dsGap_yes_iff p).2 hy), fun hn => h.2 ((dsGap_no_iff p).2 hn)⟩

/-- Theorem. On graphs in which every vertex has at most `d` neighbours, an algorithm of ratio
`r / 10000 ≤ 2` for `(d + 1)`-Set Cover gives a polynomial-time decider of the Dominating Set
gap problem. -/
theorem gapDS_maxDegree_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d r : ℕ) (hr : r ≤ 20000)
    (cited : SetCoverApprox PolyTimeAlg (d + 1) r)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  obtain ⟨A, hA, hratio⟩ := cited
  exact ⟨dsApproxDecide A, compose A hA,
    fun p hp => dsApproxDecide_correct A d r hr hratio p hp⟩

/-- Maximum degree 3 (in particular 3-regular graphs), from `FurerYu4`. -/
theorem gapDS_maxDegree3_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (cited : FurerYu4 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p 3 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) :=
  gapDS_maxDegree_decidable PolyTimeAlg PolyTime 3 15208 (by omega) cited compose

/-- Maximum degree 4 (in particular 4-regular graphs), from `FurerYu5`. -/
theorem gapDS_maxDegree4_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (cited : FurerYu5 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p 4 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) :=
  gapDS_maxDegree_decidable PolyTimeAlg PolyTime 4 17333 (by omega) cited compose

/-- Maximum degree 5 (in particular 5-regular graphs), from `FurerYu6`. -/
theorem gapDS_maxDegree5_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (cited : FurerYu6 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p 5 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) :=
  gapDS_maxDegree_decidable PolyTimeAlg PolyTime 5 18667 (by omega) cited compose


/-! ## The gap problem with a general factor -/

/-- Run the algorithm and accept exactly when its set satisfies the formula and has at most `c`
times the budget of true variables. -/
def factorGapDecide (c : ℕ) (A : MonoAlg) (p : MonoGapInstance) : Bool :=
  decide (p.formula.Satisfies (A p.formula)) && decide ((A p.formula).card ≤ c * p.budget)

/-- For every algorithm of ratio `r / 10000 ≤ c` on the formulas in which each variable occurs in
at most `k` clauses, the rule accepts every YES instance (some satisfying set has at most `b` true ones) and
rejects every NO instance with factor `c` (every satisfying set has more than `c b`). -/
theorem factorGapDecide_correct (c : ℕ) (A : MonoAlg) (k r : ℕ) (hr : r ≤ 10000 * c)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc k → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ r * S.card)
    (p : MonoGapInstance) (hp : p.formula.MaxOcc k) :
    (p.Yes → factorGapDecide c A p = true) ∧
      (p.NoFactor c → factorGapDecide c A p = false) := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    obtain ⟨hsat, hratio⟩ := hA p.formula hp S hS
    have hmul : r * S.card ≤ 10000 * c * p.budget := Nat.mul_le_mul hr hcard
    have heq : 10000 * c * p.budget = c * p.budget * 10000 := by ring
    have h1 : (A p.formula).card * 10000 ≤ c * p.budget * 10000 :=
      le_trans hratio (le_trans hmul (le_of_eq heq))
    have hle : (A p.formula).card ≤ c * p.budget :=
      Nat.le_of_mul_le_mul_right h1 (by norm_num)
    simp only [factorGapDecide, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hsat, hle⟩
  · intro hNo
    cases h : factorGapDecide c A p with
    | false => rfl
    | true =>
      simp only [factorGapDecide, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hsat, hle⟩ := h
      have hlt := hNo _ hsat
      exact absurd hlt (Nat.not_lt.mpr hle)

theorem dsGap_noFactor_iff (p : GapDSInstance) [DecidableRel p.graph.Adj] (c : ℕ) :
    (dsGap p).NoFactor c ↔ p.NoFactor c := by
  constructor
  · intro h C hC
    exact h C ((dsFormula_satisfies_iff p C).2 hC)
  · intro h S hS
    exact h S ((dsFormula_satisfies_iff p S).1 hS)

open scoped Classical in
/-- For a Dominating Set gap instance: build `φ_G` and run the rule `factorGapDecide`. -/
noncomputable def dsFactorDecide (c : ℕ) (A : MonoAlg) (p : GapDSInstance) : Bool :=
  factorGapDecide c A (dsGap p)

open scoped Classical in
/-- On graphs in which every vertex has at most `d` neighbours, an algorithm of ratio
`r / 10000 ≤ c` on the formulas with at most `d + 1` occurrences per variable gives a rule that
accepts every YES instance (`γ(G) ≤ b`) and rejects every NO instance with factor `c`
(`γ(G) > c b`). -/
theorem dsFactorDecide_correct (c : ℕ) (A : MonoAlg) (d r : ℕ) (hr : r ≤ 10000 * c)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc (d + 1) → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ r * S.card)
    (p : GapDSInstance) (hdeg : MaxDegreeLe p d) :
    (p.Yes → dsFactorDecide c A p = true) ∧ (p.NoFactor c → dsFactorDecide c A p = false) := by
  have h := factorGapDecide_correct c A (d + 1) r hr hA (dsGap p) (dsFormula_maxOcc p d hdeg)
  exact ⟨fun hy => h.1 ((dsGap_yes_iff p).2 hy), fun hn => h.2 ((dsGap_noFactor_iff p c).2 hn)⟩

/-- Theorem. On graphs in which every vertex has at most `d` neighbours, an algorithm of ratio
`r / 10000 ≤ c` for `(d + 1)`-Set Cover gives a polynomial-time decider of the Dominating Set gap
problem with factor `c`. -/
theorem gapDS_maxDegree_factor_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d r c : ℕ) (hr : r ≤ 10000 * c)
    (cited : SetCoverApprox PolyTimeAlg (d + 1) r)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsFactorDecide c A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.NoFactor c → D p = false) := by
  obtain ⟨A, hA, hratio⟩ := cited
  exact ⟨dsFactorDecide c A, compose A hA,
    fun p hp => dsFactorDecide_correct c A d r hr hratio p hp⟩

/-- Theorem. With the cited algorithm of Duh and Fürer (ratio `H_{d+1} - 1/2` on graphs of
maximum degree `d ≥ 2`), the Dominating Set gap problem with every factor `c ≥ H_{d+1} - 1/2`
has a polynomial-time decider on the graphs in which every vertex has at most `d` neighbours. -/
theorem gapDS_maxDegree_harmonic_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d c : ℕ) (hd : 2 ≤ d)
    (hc : harmonic (d + 1) - 1 / 2 ≤ (c : ℚ)) (cited : DuhFurer PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsFactorDecide c A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.NoFactor c → D p = false) := by
  have hrat : (10000 : ℚ) * (harmonic (d + 1) - 1 / 2) ≤ ((10000 * c : ℕ) : ℚ) := by
    push_cast
    linarith
  exact gapDS_maxDegree_factor_decidable PolyTimeAlg PolyTime d (10000 * c) c (le_refl _)
    (cited (d + 1) (10000 * c) (by omega) hrat) compose

/-- The `n`-th harmonic number is at most `n`. -/
theorem harmonic_le_nat (n : ℕ) : harmonic n ≤ (n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    have hpos : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_succ]
      linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ (n : ℚ))]
    have h1 : (((n + 1 : ℕ) : ℚ))⁻¹ ≤ 1 := by
      first
        | exact inv_le_one_of_one_le₀ hpos
        | exact inv_le_one hpos
    have h2 : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := Nat.cast_succ n
    linarith

/-- Theorem. On the graphs in which every vertex has at most `d ≥ 2` neighbours (in particular
the `d`-regular graphs), the Dominating Set gap problem with factor `d + 1` (`γ(G) ≤ b` versus
`γ(G) > (d + 1) b`) has a polynomial-time decider, from the cited algorithm of Duh and Fürer. -/
theorem gapDS_maxDegree_succ_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d : ℕ) (hd : 2 ≤ d) (cited : DuhFurer PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsFactorDecide (d + 1) A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.NoFactor (d + 1) → D p = false) := by
  have h := harmonic_le_nat (d + 1)
  exact gapDS_maxDegree_harmonic_decidable PolyTimeAlg PolyTime d (d + 1) hd (by linarith)
    cited compose

end Vega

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

/-!
# NP-hardness of Dominating Set on `k`-regular triangle-free graphs

The reductions of `Vega.RegularTriangleFree` and `Vega.EvenRegular` are turned into maps between
instances on `Fin n` (`oddRegInstance`, `evenRegInstance`), and the cited hardness of Dominating
Set on graphs of maximum degree 3 (`DSMaxDegree3Hard`) is transferred:

* `regularTF_odd_hard`: for odd `k ≥ 3`, a polynomial-time algorithm that decides `γ(G) ≤ b` on
  the `k`-regular triangle-free graphs implies `P = NP`;
* `regularTF_even_hard`: the same for even `k ≥ 4`.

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

namespace Vega.Public

open Vega

/-- Lemma `lem:dp` (last claim): the set `S_I = I ∪ D_I ∪ P_I` built for a choice `I ⊆ X` is a dominating set of `G`. -/
theorem choiceOutput_isDominating {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (X I D P T : Finset V) (h : IsChoiceOutput G X I D P T) : IsDominating G T := by
  exact Vega.choiceOutput_isDominating G X I D P T h

/-- Proof of Theorem `thm:additive`, item 3: for a dominating set `C` and `I = C ∩ X`, the set of the choice has at most `|C| + |X \ I|` vertices. -/
theorem choice_card_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X C I D P T : Finset V)
    (hC : IsDominating G C) (hI : I = C ∩ X) (h : IsChoiceOutput G X I D P T) :
    T.card ≤ C.card + (X \ I).card := by
  exact Vega.choice_card_le G X C I D P T hC hI h

/-- Theorem `thm:additive`, item 2: when `X` is in the family `K`, the output of `c0` has at most `|C| + |X|` vertices, for every dominating set `C`. -/
theorem c0_additive {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsDominating G C) : T.card ≤ C.card + X.card := by
  exact Vega.c0_additive G X K I D P T C h hX hC

/-- Theorem `thm:additive`, item 3: when `C ∩ X` is in the family `K`, the output of `c0` has at most `|C| + |X \ C|` vertices. -/
theorem c0_guided {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T C : Finset V) (h : IsC0Output G X K I D P T)
    (hI : C ∩ X ∈ K) (hC : IsDominating G C) : T.card ≤ C.card + (X \ (C ∩ X)).card := by
  exact Vega.c0_guided G X K I D P T C h hI hC

/-- Theorem `thm:additive`, item 2 and its last claim: a dominating set `S` no larger than the output `T` of `c0` satisfies `|S| ≤ (1 + ε) |C|` whenever `|X| ≤ ε |C|`. -/
theorem furones_one_plus_eps {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T S C : Finset V) (ε : ℚ) (h : IsC0Output G X K I D P T)
    (hX : X ∈ K) (hle : S.card ≤ T.card) (hC : IsDominating G C)
    (hXC : (X.card : ℚ) ≤ ε * C.card) : (S.card : ℚ) ≤ (1 + ε) * C.card := by
  exact Vega.furones_one_plus_eps G X K I D P T S C ε h hX hle hC hXC

/-- Theorem `thm:sqrtfurones`: with `|X| ≤ ⌊√n⌋`, a dominating set no larger than the output of `c0` has at most `|C| + ⌊√n⌋` vertices, for every dominating set `C`. -/
theorem furones_sqrt_additive {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (K : Set (Finset V)) (I D P T S C : Finset V) (n : ℕ) (h : IsC0Output G X K I D P T)
    (hX : X ∈ K) (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C)
    (hn : X.card ≤ Nat.sqrt n) : S.card ≤ C.card + Nat.sqrt n := by
  exact Vega.furones_sqrt_additive G X K I D P T S C n h hX hS hle hC hn

/-- Corollary `cor:guided`: the family of choices built from `s` dominating sets of other strategies has at most `s + 4` choices. -/
theorem guidedFamily_card_le {V : Type*} [DecidableEq V]
    (X : Finset V) (seeds : List (Finset V)) :
    (guidedFamily X seeds).card ≤ seeds.length + 4 := by
  exact Vega.guidedFamily_card_le X seeds

/-- Corollary `cor:guided`: the `|K|` computations of `c0`, each of `n + m` steps, take at most `(s + 4)(n + m)` steps in all. -/
theorem guidedFamily_cost {V : Type*} [DecidableEq V]
    (X : Finset V) (seeds : List (Finset V)) (n m : ℕ) :
    (guidedFamily X seeds).card * (n + m) ≤ (seeds.length + 4) * (n + m) := by
  exact Vega.guidedFamily_cost X seeds n m

/-- Corollary `cor:guided`: with the family of the seeds, the output of `c0` has at most `|C| + |X \ (C ∩ X)|` vertices for every seed `C` that is a dominating set. -/
theorem c0_guidedFamily_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hC : IsDominating G C) :
    T.card ≤ C.card + (X \ (C ∩ X)).card := by
  exact Vega.c0_guidedFamily_le G X seeds I D P T C h hCs hC

/-- Theorem `thm:paddedcost`, item 1: on a padded graph the set built for the choice `I` has `|I| + 1 + |P_I|` vertices. -/
theorem padded_choice_card {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (I D P T : Finset V) (hp : IsPadded G X c)
    (h : IsChoiceOutput G X I D P T) : T.card = I.card + 1 + P.card := by
  exact Vega.padded_choice_card G X c I D P T hp h

/-- Theorem `thm:paddedcost`, item 2: for `I = C ∩ X` with `C` a dominating set, the pending set is empty and the set built has `|C ∩ X| + 1` vertices. -/
theorem padded_guided_card {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (C D P T : Finset V) (hp : IsPadded G X c)
    (hC : IsDominating G C) (h : IsChoiceOutput G X (C ∩ X) D P T) :
    T.card = (C ∩ X).card + 1 := by
  exact Vega.padded_guided_card G X c C D P T hp hC h

/-- Theorem `thm:paddedcost`, item 4: on a padded graph the output of `c0` has `|I| + 1 + |P_I|` vertices for the choice `I` it keeps and at most `|J| + 1 + |P_J|` for every choice `J` of the family. -/
theorem padded_c0_exact {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (K : Set (Finset V)) (I D P T : Finset V)
    (hp : IsPadded G X c) (h : IsC0Output G X K I D P T) :
    T.card = I.card + 1 + P.card ∧
      ∀ J ∈ K, ∀ D' P' T', IsChoiceOutput G X J D' P' T' → T.card ≤ J.card + 1 + P'.card := by
  exact Vega.padded_c0_exact G X c K I D P T hp h

/-- Theorem `thm:paddedcost`, item 4: for the family `X`, `∅` and the sets `C ∩ X` of the seeds, the output of `c0` has `|X| + 1` or `|C ∩ X| + 1` vertices for one of the seeds, and at most these numbers for all of them. -/
theorem padded_c0_seeds {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (seeds : List (Finset V)) (K : Set (Finset V))
    (I D P T : Finset V) (hp : IsPadded G X c) (hseed : ∀ C ∈ seeds, IsDominating G C)
    (hK : ∀ J ∈ K, J = X ∨ J = ∅ ∨ ∃ C ∈ seeds, J = C ∩ X) (hXK : X ∈ K)
    (hCK : ∀ C ∈ seeds, C ∩ X ∈ K) (h : IsC0Output G X K I D P T) :
    (T.card = X.card + 1 ∨ ∃ C ∈ seeds, T.card = (C ∩ X).card + 1) ∧
      T.card ≤ X.card + 1 ∧ ∀ C ∈ seeds, T.card ≤ (C ∩ X).card + 1 := by
  exact Vega.padded_c0_seeds G X c seeds K I D P T hp hseed hK hXK hCK h

/-- Theorem `thm:paddedcost`, item 3: on a padded graph with `n ≥ 2|X| + 2` vertices the optimum is `γ_X + 1`, attained by the centre and a smallest subset of `X` that dominates `X`. -/
theorem padded_optimum {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (J : Finset V) (hp : IsPadded G X c)
    (hn : 2 * X.card + 2 ≤ Fintype.card V) (hJ : IsMinXDominating G X J) :
    IsMinimumDominating G (insert c J) ∧ (insert c J).card = J.card + 1 := by
  exact Vega.padded_optimum G X c J hp hn hJ

/-- Theorem `thm:paddedcost`, item 5: when `C ∩ X` is in the family for a dominating set `C`, the output of `c0` has at least `γ_X + 1` and at most `|C ∩ X| + 1` vertices. -/
theorem padded_guided_sandwich {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (J : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (hp : IsPadded G X c) (hn : 2 * X.card + 2 ≤ Fintype.card V)
    (hJ : IsMinXDominating G X J) (h : IsC0Output G X K I D P T) (hC : IsDominating G C)
    (hCK : C ∩ X ∈ K) : J.card + 1 ≤ T.card ∧ T.card ≤ (C ∩ X).card + 1 := by
  exact Vega.padded_guided_sandwich G X c J K I D P T C hp hn hJ h hC hCK

/-- Theorem `thm:paddedcost`, item 6 (a lower bound for the guided family): on a padded graph with `n ≥ 2|X| + 2` vertices, when every seed contains `X` and every choice of the family is `X`, `∅` or `C ∩ X` for a seed `C`, every output of `c0` has exactly `|X| + 1` vertices, while the optimum has `γ_X + 1`: the ratio is `(|X| + 1) / (γ_X + 1)`. -/
theorem padded_seeds_lower {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (J : Finset V) (seeds : List (Finset V))
    (K : Set (Finset V)) (I D P T : Finset V) (hp : IsPadded G X c)
    (hn : 2 * X.card + 2 ≤ Fintype.card V) (hJ : IsMinXDominating G X J)
    (hXC : ∀ C ∈ seeds, X ⊆ C)
    (hK : ∀ L ∈ K, L = X ∨ L = ∅ ∨ ∃ C ∈ seeds, L = C ∩ X)
    (h : IsC0Output G X K I D P T) :
    T.card = X.card + 1 ∧ IsMinimumDominating G (insert c J) ∧
      (insert c J).card = J.card + 1 := by
  exact Vega.padded_seeds_lower G X c J seeds K I D P T hp hn hJ hXC hK h

/-- Theorem `thm:strategy`: the concrete strategy `c0` with the guided family, quality and cost together. The family has at most `s + 4` choices; each choice costs at most `4m + 2n` steps to build and the dynamic program makes at most `2n + 1` calls and returns the size of a minimum solution of the forest part; so the choices take at most `(s + 4)((4m + 2n) + (2n + 1))` steps; and every output is a dominating set of at most `|C| + |X|` vertices for every dominating set `C` and of at most `|C| + |X \ (C ∩ X)|` vertices for every seed `C`. -/
theorem c0_strategy_guarantee {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V))
    (hX : ForestOutside G X) :
    (guidedFamily X seeds).card ≤ seeds.length + 4 ∧
    (∀ I D : Finset V, buildCost G X I D ≤ 4 * G.edgeFinset.card + 2 * Fintype.card V) ∧
    (∀ F : RF V, IsRooted G X F → F.calls ≤ 2 * Fintype.card V + 1) ∧
    (∀ I : Finset V, ∃ F : RF V, ∃ k : ℕ,
      (agg (fun v => decide (∃ x ∈ I, G.Adj x v)) F).2.2.1 = some k ∧
        (∃ D, IsMinForestPart G X I D ∧ D.card = k) ∧
        ∀ D', ForestPart G X I D' → k ≤ D'.card) ∧
    (guidedFamily X seeds).card *
        ((4 * G.edgeFinset.card + 2 * Fintype.card V) + (2 * Fintype.card V + 1)) ≤
      (seeds.length + 4) *
        ((4 * G.edgeFinset.card + 2 * Fintype.card V) + (2 * Fintype.card V + 1)) ∧
    (∀ I D P T : Finset V,
      IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T →
        IsDominating G T ∧ (∀ C : Finset V, IsDominating G C → T.card ≤ C.card + X.card) ∧
          ∀ C ∈ seeds, IsDominating G C → T.card ≤ C.card + (X \ (C ∩ X)).card) := by
  exact Vega.c0_strategy_guarantee G X seeds hX

/-- Theorem `thm:additive`, item 1 on a forest: when `X = ∅` is in the family, the output of `c0` has at most `|C|` vertices for every dominating set `C`, so it is a minimum dominating set. -/
theorem c0_forest_optimal {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hXe : X = ∅) (hX : X ∈ K)
    (hC : IsDominating G C) : T.card ≤ C.card := by
  exact Vega.c0_forest_optimal G X K I D P T C h hXe hX hC

/-- Theorem `thm:additive`, last statement on a forest: a dominating set no larger than the output of `c0`, such as the output of Furones, is a minimum dominating set. -/
theorem furones_forest_optimal {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S : Finset V) (h : IsC0Output G X K I D P T) (hXe : X = ∅) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) :
    IsDominating G S ∧ ∀ C, IsDominating G C → S.card ≤ C.card := by
  exact Vega.furones_forest_optimal G X K I D P T S h hXe hX hS hle

/-- Theorem `thm:additive`, ratio form: for `|C| > 0` the output of `c0` has at most `(1 + |X| / |C|) |C|` vertices. -/
theorem c0_ratio {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsDominating G C) (hpos : 0 < C.card) :
    (T.card : ℚ) ≤ (1 + (X.card : ℚ) / C.card) * C.card := by
  exact Vega.c0_ratio G X K I D P T C h hX hC hpos

/-- Corollary `cor:guided`: with the family of the seeds, the output of `c0` has at most `|C| + |X|` vertices for every dominating set `C`. -/
theorem c0_guidedFamily_additive {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hC : IsDominating G C) : T.card ≤ C.card + X.card := by
  exact Vega.c0_guidedFamily_additive G X seeds I D P T C h hC

/-- Corollary `cor:guided`: the same bound for a dominating set no larger than the output of `c0`, such as the output of Furones. -/
theorem furones_guidedFamily_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (seeds : List (Finset V)) (I D P T S C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hS : IsDominating G S) (hle : S.card ≤ T.card)
    (hC : IsDominating G C) :
    IsDominating G S ∧ S.card ≤ C.card + (X \ (C ∩ X)).card := by
  exact Vega.furones_guidedFamily_le G X seeds I D P T S C h hCs hS hle hC

/-- Theorem `thm:sqrtfurones`, ratio form: with `|X| ≤ ⌊√n⌋`, `⌊√n⌋ ≥ 2` and `|C| ≥ 2`, a dominating set no larger than the output of `c0` has at most `⌊√n⌋ |C|` vertices. -/
theorem furones_sqrt_ratio {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T S C : Finset V) (n : ℕ) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hS : IsDominating G S) (hle : S.card ≤ T.card) (hC : IsDominating G C)
    (hn : X.card ≤ Nat.sqrt n) (hs : 2 ≤ Nat.sqrt n) (hc : 2 ≤ C.card) :
    S.card ≤ Nat.sqrt n * C.card := by
  exact Vega.furones_sqrt_ratio G X K I D P T S C n h hX hS hle hC hn hs hc

/-- Theorem `thm:paddedcost`, item 4: if every choice `J` of the family has `|J| + |P_J| ≥ r`, the output of `c0` on a padded graph has at least `r + 1` vertices. -/
theorem padded_c0_lower {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (c : V) (K : Set (Finset V)) (I D P T : Finset V)
    (r : ℕ) (hp : IsPadded G X c) (h : IsC0Output G X K I D P T)
    (hr : ∀ J ∈ K, ∀ D' P' T', IsChoiceOutput G X J D' P' T' → r ≤ J.card + P'.card) :
    r + 1 ≤ T.card := by
  exact Vega.padded_c0_lower G X c K I D P T r hp h hr

/-- Theorem `thm:checks`, item 1: for a minimum dominating set `C`, `γ(G) ≤ |T| ≤ γ(G) + |X|`. -/
theorem check_sandwich {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (K : Set (Finset V))
    (I D P T C : Finset V) (h : IsC0Output G X K I D P T) (hX : X ∈ K)
    (hC : IsMinimumDominating G C) : C.card ≤ T.card ∧ T.card ≤ C.card + X.card := by
  exact Vega.check_sandwich G X K I D P T C h hX hC

/-- Theorem `thm:refined`, item 1: with the family of the seeds, the output of `c0` has at most `|C| + |exposed G X (C ∩ X)|` vertices for every seed `C` that is a dominating set; `exposed G X (C ∩ X)` is the set of the vertices of `X` outside `C` with no neighbour in `C ∩ X`, which is never larger than `X \ (C ∩ X)`. -/
theorem c0_guidedFamily_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hC : IsDominating G C) :
    T.card ≤ C.card + (exposed G X (C ∩ X)).card := by
  exact Vega.c0_guidedFamily_exposed G X seeds I D P T C h hCs hC

/-- Theorem `thm:refined`, item 2: when a seed `C` is a minimum dominating set and every vertex of `X` is in `C` or adjacent to a vertex of `C ∩ X`, the output of `c0` is a minimum dominating set, for every size of `X`. -/
theorem c0_guidedFamily_exact {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (I D P T C : Finset V)
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hCs : C ∈ seeds) (hC : IsMinimumDominating G C)
    (hX : ∀ x ∈ X, x ∈ C ∩ X ∨ ∃ y ∈ C ∩ X, G.Adj y x) : T.card = C.card := by
  exact Vega.c0_guidedFamily_exact G X seeds I D P T C h hCs hC hX

/-- Theorem `thm:refined`, item 3: the steps counted by the implementation (`pyChoiceSteps`: vertices visited and adjacency entries read by `_solve_choice` of `furones/almost_tree.py`) for the `|K| ≤ s + 4` choices of the guided family are at most `(s + 4)(4n + 8m)` in all, whatever the sets chosen by the dynamic program. -/
theorem pyChoiceSteps_total {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (seeds : List (Finset V)) (D : Finset V → Finset V) :
    ∑ I ∈ guidedFamily X seeds, pyChoiceSteps G X I (D I) ≤
      (seeds.length + 4) * (4 * Fintype.card V + 8 * G.edgeFinset.card) := by
  exact Vega.pyChoiceSteps_total G X seeds D

/-- Theorem `thm:portfolio`, item 1: the output of the portfolio is a dominating set no larger than the set of any strategy; if `c0` with the guided family is in the portfolio, it has at most `|C| + |exposed G X (C ∩ X)|` vertices for every seed `C` that is a dominating set. -/
theorem portfolio_exposed {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (seeds : List (Finset V)) (I D P T C S : Finset V) (cs : List (Finset V))
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hT : T ∈ cs) (hS : IsPortfolioOutput G cs S) (hCs : C ∈ seeds) (hC : IsDominating G C) :
    IsDominating G S ∧ S.card ≤ C.card + (exposed G X (C ∩ X)).card := by
  exact Vega.portfolio_exposed G X seeds I D P T C S cs h hT hS hCs hC

/-- Theorem `thm:portfolio`, item 2: if a seed `C` is a minimum dominating set and no vertex of `X` is exposed to `C ∩ X`, the output of the portfolio is a minimum dominating set. -/
theorem portfolio_exact {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (seeds : List (Finset V)) (I D P T C S : Finset V) (cs : List (Finset V))
    (h : IsC0Output G X (↑(guidedFamily X seeds) : Set (Finset V)) I D P T)
    (hT : T ∈ cs) (hS : IsPortfolioOutput G cs S) (hCs : C ∈ seeds)
    (hC : IsMinimumDominating G C) (hX : ∀ x ∈ X, x ∈ C ∩ X ∨ ∃ y ∈ C ∩ X, G.Adj y x) :
    S.card = C.card := by
  exact Vega.portfolio_exact G X seeds I D P T C S cs h hT hS hCs hC hX

/-- Theorem `thm:portfolio`, item 3: the steps of the portfolio are linear in `n + m`, given a linear bound for each strategy other than `c0`, whose steps are at most `(s + 4)(4n + 8m)`. -/
theorem portfolio_steps_linear {ι : Type*} (S : Finset ι) (steps c : ι → ℕ)
    (n m s c0 : ℕ) (h0 : c0 ≤ (s + 4) * (4 * n + 8 * m))
    (h : ∀ i ∈ S, steps i ≤ c i * (n + m)) :
    c0 + ∑ i ∈ S, steps i ≤ (8 * (s + 4) + ∑ i ∈ S, c i) * (n + m) := by
  exact Vega.portfolio_steps_linear S steps c n m s c0 h0 h

/-- Lemma `lem:dp`: for a graph `G` with `G - X` acyclic, the dynamic program of `c0` returns the size of a minimum solution of the forest part at `I`. The forest rooted for the program is obtained inside the proof (`Vega.exists_rooted`). -/
theorem dp_minimum {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (X I : Finset V)
    (hX : ForestOutside G X) (near : V → Bool)
    (hnear : ∀ v, near v = true ↔ ∃ x ∈ I, G.Adj x v) :
    ∃ F : RF V, ∃ k, (agg near F).2.2.1 = some k ∧
      (∃ D, IsMinForestPart G X I D ∧ D.card = k) ∧
      ∀ D', ForestPart G X I D' → k ≤ D'.card := by
  exact Vega.dp_minimum_forest G X I hX near hnear

/-- Lemma `lem:dp`: the dynamic program makes `2 |V(G - X)| + 1` calls, each a constant number of additions and minima, so its work is linear in the size of the forest. -/
theorem dp_calls {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (F : RF V)
    (hF : IsRooted G X F) : F.calls = 2 * F.verts.card + 1 := by
  exact Vega.dp_calls G X F hF

/-- Theorem `thm:portfolio`, item 3, from the programs: the steps of the whole of Furones are linear in `n + m`. The strategies written as programs enter with the steps of their programs (`reverseDelete`, `closedDegree`, `maxCoverage`, `lowDegreeWitness`, `mediumDegreeWitness`, `ownerWitness`, `spanningForestSteps` on the forest `forestGraph G`, `bipartitePass`, `fourSeeds`, `unionReprune` and the pendant and isolated cascade `cascRun`), `baker_ptas` with the cited bound of Baker, the other passes, the auxiliary graph and the two swap searches as in `Vega.StrategyOps` and `Vega.SwapSteps`. -/
theorem furones_programs_linear {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (seeds₁ seeds₂ : List (Finset V))
    (D₁ D₂ : Finset V → Finset V) (D : Finset V) (pos pos₁ pos₂ : V → ℕ)
    (r₁ r₂ r₃ r₄ : RDMode) [DecidableRel (forestGraph G).Adj] (S : Finset V)
    (cands : List (Finset V))
    (bakerSteps : ℕ → ℕ → ℕ) (c nK : ℕ) (hB : BakerSteps bakerSteps c)
    (hK : nK ≤ Fintype.card V)
    (o : Oracle V) (f : ℕ) (st st' : Cas V) (b : ℕ)
    (hq : st.queue.length ≤ st.inq.card)
    (hb : st.budget ≤ 8 * (Fintype.card V + G.edgeFinset.card))
    (hr : cascRun G o f st = (st', b))
    (go₁ go₂ : Fin 4 → ℕ → Bool) (st₁ st₂ : Fin 4 → ℕ → IterState V) (fuel₁ fuel₂ : Fin 4 → ℕ) :
    (∑ I ∈ guidedFamily X seeds₁, pyChoiceSteps G X I (D₁ I)) +
      (∑ I ∈ guidedFamily X seeds₂, pyChoiceSteps G X I (D₂ I)) +
      ((reverseDelete G r₁).2 + (reverseDelete G r₂).2 + (reverseDelete G r₃).2 +
        (reverseDelete G r₄).2 + (closedDegree G).2 + (maxCoverage G).2 +
        (lowDegreeWitness G).2 + (mediumDegreeWitness G).2 +
        (ownerWitness G pos₁ OwnerMode.late).2 + (ownerWitness G pos₂ OwnerMode.early).2 +
        spanningForestSteps G (forestGraph G) S + (bipartitePass G).2 + (fourSeeds G).2 +
        (unionReprune G cands).2 + (b + Fintype.card V)) +
      (opsSteps G (withRecord (bakerOps D) D) + bakerSteps nK 1 +
        opsSteps G (auxiliaryOps D) + 19 * opsSteps G (recordOps D)) +
      auxGraphSteps G pos + callWork G go₁ st₁ fuel₁ + callWork G go₂ st₂ fuel₂ ≤
    (8 * (seeds₁.length + 4) + 8 * (seeds₂.length + 4) + cands.length + 8 * c + 1600) *
      (Fintype.card V + G.edgeFinset.card) := by
  exact Vega.furones_programs_linear G X seeds₁ seeds₂ D₁ D₂ D pos pos₁ pos₂ r₁ r₂ r₃ r₄ S cands
    bakerSteps c nK hB hK o f st st' b hq hb hr go₁ go₂ st₁ st₂ fuel₁ fuel₂

/-- Theorem thm-main. The forest gap reduction condition implies P = NP. -/
theorem thm_main (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (hard : GapDSHard PolyTime PEqNP)
    (compose : C0GapCompose PolyTimeReduction PolyTime)
    (condition : ForestGapCondition PolyTimeReduction) : PEqNP :=
  Vega.thm_main PolyTimeReduction PolyTime PEqNP hard compose condition

/-- Section `sec:main`: the output of the Lean algorithm Furones is the output of a portfolio, so it is a dominating set no larger than the set of each strategy. -/
theorem furonesAlg_portfolio (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsPortfolioOutput G (furonesList G) (furonesAlg n G) := by
  exact Vega.furonesAlg_portfolio n G

open scoped Classical in
/-- Section `sec:main`: the steps of the Lean algorithm Furones are at most `95 n + 90 m + 3`. -/
theorem furonesSteps_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesSteps G ≤ 95 * n + 90 * G.edgeFinset.card + 3 := by
  exact Vega.furonesSteps_le G

open scoped Classical in
/-- Section `sec:main`: the steps of the Lean algorithm Furones on a graph on `n` vertices are at most `95 (n + n ^ 2) + 3`. -/
theorem furonesSteps_bound {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesSteps G ≤ 95 * (n + n * n) + 3 := by
  exact Vega.furonesSteps_bound G

/-- Section `sec:main`: the Lean algorithm Furones is polynomial-time, from the model of running time `FuronesRuns`. -/
theorem furones_polyOf (RunsIn : DSAlg → (ℕ → ℕ) → Prop) (h : FuronesRuns RunsIn) :
    PolyOf RunsIn furonesAlg := by
  exact Vega.furones_polyOf RunsIn h

/-- Section `sec:main`: every mode of `reverse_delete_dominating_set` returns a dominating set. -/
theorem reverseDelete_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (mode : RDMode) : IsDominating G (reverseDelete G mode).1 := by
  exact Vega.reverseDelete_dominating G mode

/-- Section `sec:main`: the pruning keeps a dominating set dominating. -/
theorem prune_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (hD : IsDominating G D) :
    IsDominating G (prune G D).1 := by
  exact Vega.prune_dominating G D hD

/-- Section `sec:main`: `greedy_closed_degree_dominating_set` returns a dominating set. -/
theorem closedDegree_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsDominating G (closedDegree G).1 := by
  exact Vega.closedDegree_dominating G

/-- Section `sec:main`: `low_degree_witness_dominating_set` returns a dominating set. -/
theorem lowDegreeWitness_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsDominating G (lowDegreeWitness G).1 := by
  exact Vega.lowDegreeWitness_dominating G

/-- Section `sec:main`: `medium_degree_witness_dominating_set` returns a dominating set. -/
theorem mediumDegreeWitness_dominating {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : IsDominating G (mediumDegreeWitness G).1 := by
  exact Vega.mediumDegreeWitness_dominating G

/-- Section `sec:main`: `greedy_max_coverage_dominating_set` returns a dominating set. -/
theorem maxCoverage_dominating {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsDominating G (maxCoverage G).1 := by
  exact Vega.maxCoverage_dominating G

/-- Section `sec:main`: the output of Furones with the extra strategies is the output of a portfolio, so it is a dominating set no larger than the set of each strategy. -/
theorem furonesAlgWith_portfolio (ex : List ExtraSet) (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsPortfolioOutput G (furonesListWith ex G) (furonesAlgWith ex n G) := by
  exact Vega.furonesAlgWith_portfolio ex n G

open scoped Classical in
/-- Section `sec:main`: if each of the extra strategies takes at most `c (n + n ^ 2) + d` steps, Furones with them takes at most `(95 + s c)(n + n ^ 2) + 3 + s d` steps, for `s` extra strategies. -/
theorem furonesStepsWith_bound (ex : List ExtraSet) (c d : ℕ)
    (hex : ∀ E ∈ ex, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), E.steps n G ≤ c * (n + n * n) + d)
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    furonesStepsWith ex G ≤ (95 + ex.length * c) * (n + n * n) + (3 + ex.length * d) := by
  exact Vega.furonesStepsWith_bound ex c d hex G

/-- Section `sec:main`: Furones with the extra strategies is polynomial-time, from the model of running time `FuronesRunsWith`. -/
theorem furonesWith_polyOf (RunsIn : DSAlg → (ℕ → ℕ) → Prop) (ex : List ExtraSet) (c d : ℕ)
    (hex : ∀ E ∈ ex, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), E.steps n G ≤ c * (n + n * n) + d)
    (h : FuronesRunsWith ex RunsIn) : PolyOf RunsIn (furonesAlgWith ex) := by
  exact Vega.furonesWith_polyOf RunsIn ex c d hex h

/-- The decision rule `approxGapDecide` with an algorithm of ratio `1.5208` accepts every YES
instance and rejects every NO instance of the gap problem for monotone formulas in which each
of the variables occurs in at most four clauses. -/
theorem approxGapDecide_correct (A : MonoAlg)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc 4 → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ 15208 * S.card)
    (p : MonoGapInstance) (hp : p.formula.MaxOcc 4) :
    (p.Yes → approxGapDecide A p = true) ∧ (p.No → approxGapDecide A p = false) := by
  exact Vega.approxGapDecide_correct A hA p hp

/-- With the cited algorithm of Fürer and Yu, the gap problem for monotone formulas in which
each variable occurs in at most four clauses has a polynomial-time decider. -/
theorem gap_maxOcc4_decidable (PolyTimeAlg : MonoAlg → Prop) (PolyTime : MonoGapDecider → Prop)
    (cited : FurerYu4 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (approxGapDecide A)) :
    ∃ D : MonoGapDecider, PolyTime D ∧ ∀ p : MonoGapInstance, p.formula.MaxOcc 4 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  exact Vega.gap_maxOcc4_decidable PolyTimeAlg PolyTime cited compose

/-- The rule `approxGapDecide` with an algorithm of ratio `r / 10000 ≤ 2` decides the gap problem on
the formulas with at most `k` occurrences per variable. -/
theorem approxGapDecide_correct_of (A : MonoAlg) (k r : ℕ) (hr : r ≤ 20000)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc k → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ r * S.card)
    (p : MonoGapInstance) (hp : p.formula.MaxOcc k) :
    (p.Yes → approxGapDecide A p = true) ∧ (p.No → approxGapDecide A p = false) := by
  exact Vega.approxGapDecide_correct_of A k r hr hA p hp

/-- On graphs of maximum degree at most `d`, the rule `dsApproxDecide` decides the Dominating Set gap
problem. -/
theorem dsApproxDecide_correct (A : MonoAlg) (d r : ℕ) (hr : r ≤ 20000)
    (hA : ∀ φ : MonotoneCNF, φ.MaxOcc (d + 1) → ∀ S : Finset (Fin φ.nvars), φ.Satisfies S →
      φ.Satisfies (A φ) ∧ (A φ).card * 10000 ≤ r * S.card)
    (p : GapDSInstance) (hdeg : MaxDegreeLe p d) :
    (p.Yes → dsApproxDecide A p = true) ∧ (p.No → dsApproxDecide A p = false) := by
  exact Vega.dsApproxDecide_correct A d r hr hA p hdeg

/-- On graphs of maximum degree at most `d`, an algorithm of ratio `r / 10000 ≤ 2` for
`(d + 1)`-Set Cover gives a polynomial-time decider of the Dominating Set gap problem. -/
theorem gapDS_maxDegree_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d r : ℕ) (hr : r ≤ 20000)
    (cited : SetCoverApprox PolyTimeAlg (d + 1) r)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  exact Vega.gapDS_maxDegree_decidable PolyTimeAlg PolyTime d r hr cited compose

/-- On graphs of maximum degree at most 3, from `FurerYu4`, the Dominating Set gap problem has a
polynomial-time decider. -/
theorem gapDS_maxDegree3_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (cited : FurerYu4 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p 3 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  exact Vega.gapDS_maxDegree3_decidable PolyTimeAlg PolyTime cited compose

/-- On graphs of maximum degree at most 4, from `FurerYu5`, the Dominating Set gap problem has a
polynomial-time decider. -/
theorem gapDS_maxDegree4_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (cited : FurerYu5 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p 4 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  exact Vega.gapDS_maxDegree4_decidable PolyTimeAlg PolyTime cited compose

/-- On graphs of maximum degree at most 5, from `FurerYu6`, the Dominating Set gap problem has a
polynomial-time decider. -/
theorem gapDS_maxDegree5_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (cited : FurerYu6 PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsApproxDecide A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p 5 →
      (p.Yes → D p = true) ∧ (p.No → D p = false) := by
  exact Vega.gapDS_maxDegree5_decidable PolyTimeAlg PolyTime cited compose

/-- On graphs of maximum degree at most `d`, an algorithm of ratio `r / 10000 ≤ c` for
`(d + 1)`-Set Cover gives a polynomial-time decider of the Dominating Set gap problem with
factor `c` (`γ(G) ≤ b` versus `γ(G) > c b`). -/
theorem gapDS_maxDegree_factor_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d r c : ℕ) (hr : r ≤ 10000 * c)
    (cited : SetCoverApprox PolyTimeAlg (d + 1) r)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsFactorDecide c A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.NoFactor c → D p = false) := by
  exact Vega.gapDS_maxDegree_factor_decidable PolyTimeAlg PolyTime d r c hr cited compose

/-- With the cited algorithm of Duh and Fürer, the Dominating Set gap problem with every factor
`c ≥ H_{d+1} - 1/2` has a polynomial-time decider on the graphs of maximum degree `d ≥ 2`. -/
theorem gapDS_maxDegree_harmonic_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d c : ℕ) (hd : 2 ≤ d)
    (hc : harmonic (d + 1) - 1 / 2 ≤ (c : ℚ)) (cited : DuhFurer PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsFactorDecide c A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.NoFactor c → D p = false) := by
  exact Vega.gapDS_maxDegree_harmonic_decidable PolyTimeAlg PolyTime d c hd hc cited compose

/-- On the graphs of maximum degree `d ≥ 2`, the Dominating Set gap problem with factor `d + 1`
has a polynomial-time decider, from the cited algorithm of Duh and Fürer. -/
theorem gapDS_maxDegree_succ_decidable (PolyTimeAlg : MonoAlg → Prop)
    (PolyTime : GapDSDecider → Prop) (d : ℕ) (hd : 2 ≤ d) (cited : DuhFurer PolyTimeAlg)
    (compose : ∀ A : MonoAlg, PolyTimeAlg A → PolyTime (dsFactorDecide (d + 1) A)) :
    ∃ D : GapDSDecider, PolyTime D ∧ ∀ p : GapDSInstance, MaxDegreeLe p d →
      (p.Yes → D p = true) ∧ (p.NoFactor (d + 1) → D p = false) := by
  exact Vega.gapDS_maxDegree_succ_decidable PolyTimeAlg PolyTime d hd cited compose

/-- The reduction for odd `k ≥ 3`: every graph in which each vertex has at most `k` neighbours
is mapped to a `k`-regular triangle-free graph whose domination number is shifted by a known
amount. -/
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
  exact Vega.maxDegree_oddRegular_reduction k hk3 hodd G hle

/-- The reduction for even `k ≥ 4`: every graph in which each vertex has at most `k` neighbours
is mapped to a `k`-regular triangle-free graph whose domination number is shifted by a known
amount. -/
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
  exact Vega.maxDegree_evenRegular_reduction k hk4 heven G hle

/-- For odd `k ≥ 3`: from the cited NP-hardness of Dominating Set on graphs of maximum degree 3,
a polynomial-time algorithm that decides `γ(G) ≤ b` on the `k`-regular triangle-free graphs
implies `P = NP`. -/
theorem regularTF_odd_hard (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (k : ℕ)
    (hk3 : 3 ≤ k) (hodd : k % 2 = 1) (hard : DSMaxDegree3Hard PolyTime PEqNP)
    (compose : ∀ A : GapDSDecider, PolyTime A →
      PolyTime (fun (p : GapDSInstance) => A (oddRegInstance k p)))
    (alg : ∃ A : GapDSDecider, PolyTime A ∧
      ∀ p : GapDSInstance, RegularTF p k → (A p = true ↔ p.Yes)) : PEqNP := by
  exact Vega.regularTF_odd_hard PolyTime PEqNP k hk3 hodd hard compose alg

/-- For even `k ≥ 4`: from the cited NP-hardness of Dominating Set on graphs of maximum degree 3,
a polynomial-time algorithm that decides `γ(G) ≤ b` on the `k`-regular triangle-free graphs
implies `P = NP`. -/
theorem regularTF_even_hard (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (k : ℕ)
    (hk4 : 4 ≤ k) (heven : k % 2 = 0) (hard : DSMaxDegree3Hard PolyTime PEqNP)
    (compose : ∀ A : GapDSDecider, PolyTime A →
      PolyTime (fun (p : GapDSInstance) => A (evenRegInstance k p)))
    (alg : ∃ A : GapDSDecider, PolyTime A ∧
      ∀ p : GapDSInstance, RegularTF p k → (A p = true ↔ p.Yes)) : PEqNP := by
  exact Vega.regularTF_even_hard PolyTime PEqNP k hk4 heven hard compose alg

/-- Theorem `thm-main` with a general factor `c`: the forest gap reduction condition with factor
`c` implies `P = NP`. -/
theorem thm_main_factor (c : ℕ) (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) (PEqNP : Prop) (hard : GapDSHardFactor PolyTime PEqNP c)
    (compose : C0FactorCompose c PolyTimeReduction PolyTime)
    (condition : ForestGapConditionFactor c PolyTimeReduction) : PEqNP := by
  exact Vega.thm_main_factor c PolyTimeReduction PolyTime PEqNP hard compose condition

/-- Theorem `thm-main` with a real factor `ρ ≥ 0` on a class `S` of instances. -/
theorem thm_main_real (S : GapDSInstance → Prop) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (PolyTimeReduction : ForestGapReduction → Prop) (PolyTime : GapDSDecider → Prop)
    (PEqNP : Prop) (hard : GapDSHardOn PolyTime PEqNP S ρ)
    (compose : C0RealCompose ρ PolyTimeReduction PolyTime)
    (condition : ForestGapConditionOn S ρ PolyTimeReduction) : PEqNP := by
  exact Vega.thm_main_real S ρ hρ PolyTimeReduction PolyTime PEqNP hard compose condition

/-- Theorem `thm-main` on graphs of maximum degree `B` with the factor `ln B - K ln ln B` of the
cited hardness `ChlebikDegreeHard`. -/
theorem thm_main_log (PolyTimeReduction : ForestGapReduction → Prop)
    (PolyTime : GapDSDecider → Prop) (PEqNP : Prop)
    (cited : ChlebikDegreeHard PolyTime PEqNP) :
    ∃ (K : ℝ) (B₀ : ℕ), 0 < K ∧ ∀ B : ℕ, B₀ ≤ B →
      0 ≤ Real.log (B : ℝ) - K * Real.log (Real.log (B : ℝ)) →
      C0RealCompose (Real.log (B : ℝ) - K * Real.log (Real.log (B : ℝ)))
        PolyTimeReduction PolyTime →
      ForestGapConditionOn
        (fun (p : GapDSInstance) => ∀ (x : Fin p.n) (T : Finset (Fin p.n)),
          (∀ v ∈ T, p.graph.Adj v x) → T.card ≤ B)
        (Real.log (B : ℝ) - K * Real.log (Real.log (B : ℝ))) PolyTimeReduction → PEqNP := by
  exact Vega.thm_main_log PolyTimeReduction PolyTime PEqNP cited

end Vega.Public
