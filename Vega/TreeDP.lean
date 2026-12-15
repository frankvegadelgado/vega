module

public import Vega.Modulator

@[expose] public section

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
