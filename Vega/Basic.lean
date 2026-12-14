module

public import Mathlib

@[expose] public section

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
