import GeneralDeltaChallenges.TrackNetLeast

/-! # Ordering successive differences of nested separations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def covers (G : V → V → Prop) (X H : Set V) :=
  ∀ u ∈ X, ∀ v ∉ X, G u v → u ∈ H ∨ v ∈ H

def layout (G : V → V → Prop) (b : ℕ) (f : V → ℕ) :=
  Injective f ∧ ∀ i : ℕ, ∃ H : Set V, H.ncard ≤ b ∧ covers G {x | f x < i} H

def early (p : Fin (n+1) → V) (i : ℕ) := {x | ∃ a, p a = x ∧ a.val < i}

def late (p : Fin (n+1) → V) (i : ℕ) := {x | ∃ a, p a = x ∧ i ≤ a.val}

structure Ladder (G : V → V → Prop) (p : Fin (n+1) → V) (b : ℕ)
    (A B : ℕ → Set V) : Prop where
  cut : ∀ i, Split G (early p i) (late p i) (A i) (B i)
  bound : ∀ i, (A i ∩ B i).ncard ≤ b
  increasing : Monotone A
  empty : A 0 = ∅
  full : A (n+1) = Set.univ

def Ladders : Prop :=
  ∀ {V : Type} [Fintype V] {n b : ℕ} (G : V → V → Prop) (p : Fin (n+1) → V),
    (∀ i, capacity G (early p i) (late p i) b) → ∃ A B, Ladder G p b A B

def layers (A : ℕ → Set V) (z : V → ℕ) :=
  ∀ i x, x ∈ A i ↔ z x < i

def MakeLayers : Prop :=
  ∀ {V : Type} {n b : ℕ} (G : V → V → Prop) (p : Fin (n+1) → V)
    (A B : ℕ → Set V), Ladder G p b A B → ∃ z, layers A z

def refineSet (z f : V → ℕ) (i j : ℕ) :=
  {v | z v < i ∨ z v = i ∧ f v < j}

def TieBreak : Prop :=
  ∀ {V : Type} [Fintype V] (z f : V → ℕ), Injective f → ∃ g : V → ℕ, Injective g ∧
    ∀ t, ∃ i j, {x | g x < t} = refineSet z f i j

def extendsOff (G G' : V → V → Prop) (p : Fin (n+1) → V) :=
  ∀ u v, u ∉ Set.range p → v ∉ Set.range p → G u v → G' u v

def LayerCover : Prop :=
  ∀ {V : Type} [Fintype V] {n b k : ℕ} (G G' : V → V → Prop) (p : Fin (n+1) → V)
    (A B : ℕ → Set V) (z f : V → ℕ), Ladder G p b A B → layers A z → layout G' k f →
    extendsOff G G' p → ∀ i j, ∃ H : Set V, H.ncard ≤ k + (2*b+1) ∧
      covers G (refineSet z f i j) H

def AddTrack : Prop :=
  ∀ {V : Type} [Fintype V] {n b k : ℕ} (G G' : V → V → Prop) (p : Fin (n+1) → V)
    (f : V → ℕ), layout G' k f → extendsOff G G' p →
    (∀ i, capacity G (early p i) (late p i) b) → ∃ g, layout G (k + (2*b+1)) g

end GroupOptimization.GeneralDeltaIP.TrackNet
