import GeneralDeltaChallenges.FencesSetup

/-! # Adding all omitted components incident with a retained set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.LiftGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D R S T Z U X Y : Set V} {P : ℕ → ℕ → Set V} {o : V} {G : Scene E V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}

def bulk (a b : E → V) (H : Set E) (U Z X : Set V) :=
  X ∪ {v | ∃ T, Torso.Region a b H U Z T ∧
    (Torso.fringe a b H Z T ∩ X).Nonempty ∧ v ∈ T}

def Enlarge : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (U Z X : Set V),
    Z ⊆ U → X ⊆ Z → Tied Prod.fst Prod.snd (Torso.roads a b H U Z) X →
    let B := bulk a b H U Z X
    B ⊆ U ∧ B ∩ Z = X ∧ Tied a b H B

def Touch : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (U Z X S : Set V),
    Z ⊆ U → X ⊆ Z → S ⊆ U → Tied a b H S → (S ∩ Z).Nonempty →
    (S ∩ bulk a b H U Z X).Nonempty →
    (S ∩ Z ∩ X).Nonempty ∨ touch Prod.fst Prod.snd (Torso.roads a b H U Z) (S ∩ Z) X

def Safe : Prop :=
  ∀ {E V F : Type} {a b : E → V} {H : Set E} {U Z X S : Set V}
    {m k : ℕ} {p : Fin (m+1) → V} {c d : V × V → F} {q : Fin (m+1) → F}
    {P : ℕ → ℕ → Set V} {x y u v : ℕ} {R A : Set V},
    Window Prod.fst Prod.snd (Torso.roads a b H U Z) p c d q Z P k x y u v R A →
    Z ⊆ U → X ⊆ A → S ⊆ U → Tied a b H S → (S ∩ Z).Nonempty →
    Disjoint (S ∩ Z) (A ∪ R) → Disjoint S (bulk a b H U Z X)

def Dirty : Prop :=
  ∀ {E V : Type} {G : Scene E V} {o : V} {Z X B : Set V},
    let H := Torso.ordinary G o
    ¬ Torso.Clean G H {o}ᶜ Z X → bulk G.a G.b H {o}ᶜ Z X ⊆ B →
    B ⊆ {o}ᶜ → Disjoint B G.rim → ∃ w ∈ B, Adj G.a G.b G.graph o w

end GroupOptimization.GeneralDeltaIP.LiftGrid
