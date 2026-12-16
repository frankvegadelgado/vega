module

public import Vega.Furones
public import Vega.Hardness

@[expose] public section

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
