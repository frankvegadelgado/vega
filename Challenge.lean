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
measured on the implementation, which counts the adjacency accesses of each strategy
(`furones/steps.py`, `car/car_portfolio_steps.py`), and are not proved here.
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

end Vega

/-!
## The statements compared by the comparator

Each theorem below restates, with explicit binders, a theorem of the modules above; the label
named in its comment is the statement of the paper (`doc/paper.tex`) that it formalizes.
-/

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

end Vega.Public
