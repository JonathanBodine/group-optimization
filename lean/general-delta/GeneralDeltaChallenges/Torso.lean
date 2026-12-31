import GeneralDeltaChallenges.WallGraphSector

/-! # The graph on the retained vertices of a division -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

def fringe (a b : E → V) (H : Set E) (Z T : Set V) :=
  {x ∈ Z | ∃ y ∈ T, Adj a b H y x}

structure Region (a b : E → V) (H : Set E) (A Z T : Set V) : Prop where
  live : T.Nonempty
  inside : T ⊆ A \ Z
  tied : Tied a b H T
  full : ∀ x ∈ T, ∀ y ∈ A \ Z, Adj a b H x y → y ∈ T

def Small (a b : E → V) (H : Set E) (A Z : Set V) :=
  ∀ T ⊆ A \ Z, Tied a b H T → (fringe a b H Z T).ncard ≤ 3

def roads (a b : E → V) (H : Set E) (A Z : Set V) : Set (V × V) :=
  {p | p.1 ∈ Z ∧ p.2 ∈ Z ∧ p.1 ≠ p.2 ∧
    (Adj a b H p.1 p.2 ∨ ∃ T, Region a b H A Z T ∧
      p.1 ∈ fringe a b H Z T ∧ p.2 ∈ fringe a b H Z T)}

def Four (a b : E → V) (H : Set E) (A K : Set V) :=
  ∀ U ⊆ A \ K, U.Nonempty → 4 ≤ (fringe a b H (A \ U) U).ncard

def Maximal : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z : Set V),
    (∀ T ⊆ A \ Z, T.Nonempty → Tied a b H T →
      ∃ U, Region a b H A Z U ∧ T ⊆ U) ∧
    (∀ T U, Region a b H A Z T → Region a b H A Z U → (T ∩ U).Nonempty → T = U)

def Trace : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z S : Set V),
    S ⊆ A → Tied a b H S → Tied Prod.fst Prod.snd (roads a b H A Z) (S ∩ Z)

def Trim : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z U : Set V),
    Z ⊆ A → Small a b H A Z → U ⊆ Z →
    (fringe Prod.fst Prod.snd (roads a b H A Z) (Z \ U) U).ncard ≤ 3 →
    Small a b H A (Z \ U)

def Reduce : Prop :=
  ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A K : Set V), K ⊆ A →
    ∃ Z, K ⊆ Z ∧ Z ⊆ A ∧ Small a b H A Z ∧ Four Prod.fst Prod.snd (roads a b H A Z) Z K

end GroupOptimization.GeneralDeltaIP.Torso
