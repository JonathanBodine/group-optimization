import GeneralDeltaChallenges.JumpShortcut

/-! # Separations for the track graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def link (G : V → V → Prop) (D : Set V) (x y : V) :=
  x ∈ D ∧ y ∈ D ∧ G x y

def connects (G : V → V → Prop) (D : Set V) (x y : V) :=
  x ∈ D ∧ y ∈ D ∧ Relation.ReflTransGen (link G D) x y

def joins (G : V → V → Prop) (D X Y : Set V) :=
  ∃ x ∈ X, ∃ y ∈ Y, connects G D x y

def pack (G : V → V → Prop) (X Y : Set V) (D : I → Set V) :=
  Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧ ∀ i, joins G (D i) X Y

def capacity (G : V → V → Prop) (X Y : Set V) (b : ℕ) :=
  ∀ {k : ℕ} (D : Fin k → Set V), pack G X Y D → k ≤ b

structure Split (G : V → V → Prop) (X Y A B : Set V) : Prop where
  cover : A ∪ B = Set.univ
  first : X ⊆ A
  last : Y ⊆ B
  forbid : ∀ u v, u ∉ B → v ∉ A → ¬G u v

def Menger : Prop :=
  ∀ {V : Type} [Fintype V] (G : V → V → Prop) (X Y : Set V) (b : ℕ),
    capacity G X Y b → ∃ A B, Split G X Y A B ∧ (A ∩ B).ncard ≤ b

end GroupOptimization.GeneralDeltaIP.TrackNet
