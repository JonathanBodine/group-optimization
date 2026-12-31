import GeneralDeltaChallenges.TerraceDock

/-! # Edges of an induced strip and their vertex cuts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def sub (a : E → V) (H : Set E) := a ∘ (Subtype.val : H → E)

def induced (a b : E → V) (H : Set E) (X : Set V) :=
  {e | e ∈ H ∧ a e ∈ X ∧ b e ∈ X}

def Restricted : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (A : Set V),
    whole (sub a H) (sub b H) A ↔ Tied a b H A

def Adjacent : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (x y : V),
    Adj (sub a H) (sub b H) Set.univ x y ↔ Adj a b H x y

def Lift : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (X A : Set V),
    A ⊆ X → Tied a b H A → Tied a b (induced a b H X) A

def Retain : Prop :=
  ∀ {E V F I : Type} (a b : E → V) (H : Set E) (X : Set V)
    (l r : F → I) (R : I → Set V),
    Model a b H l r R → (∀ j, R j ⊆ X) →
    Model a b (induced a b H X) l r R

def Read : Prop :=
  ∀ {E V F I : Type} (a b : E → V) (H : Set E) (l r : F → I) (R : I → Set V),
    Model a b H l r R → Model (sub a H) (sub b H) Set.univ l r R

def Spread : Prop :=
  ∀ {E V : Type} (a b : E → V) (H : Set E) (A : Set V), Tied a b H A →
    A.Subsingleton ∨ A ⊆ vertices a b H

def Push : Prop :=
  ∀ {E V : Type} (a b : E → V) (H L : Set E) (A : Set V) (c : V → V),
    Tied a b H A →
    (∀ e ∈ H, e ∈ L ∨ c (a e) = c (b e)) →
    Tied (c ∘ a) (c ∘ b) L (c '' A)

end GroupOptimization.GeneralDeltaIP.Terrace
