import GeneralDeltaChallenges.Torso

/-! # Simultaneously lifting disjoint connected sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

def uses (a b : E → V) (H : Set E) (Z S T : Set V) :=
  ∃ x ∈ S ∩ fringe a b H Z T, ∃ y ∈ S ∩ fringe a b H Z T, x ≠ y

def expand (a b : E → V) (H : Set E) (A Z S : Set V) :=
  S ∪ {v | ∃ T, Region a b H A Z T ∧ uses a b H Z S T ∧ v ∈ T}

def Lift : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z S : Set V),
    Z ⊆ A → S ⊆ Z → Tied Prod.fst Prod.snd (roads a b H A Z) S →
    let R := expand a b H A Z S
    R ⊆ A ∧ R ∩ Z = S ∧ Tied a b H R

def Apart : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z S U : Set V),
    Small a b H A Z → S ⊆ Z → U ⊆ Z → Disjoint S U →
    Disjoint (expand a b H A Z S) (expand a b H A Z U)

end GroupOptimization.GeneralDeltaIP.Torso
