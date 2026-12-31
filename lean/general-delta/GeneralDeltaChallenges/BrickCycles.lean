import GeneralDeltaChallenges.BrickBound

/-! # Recognizing separate brick cycles in the dual space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

def zone (b : J → Set E) (c : J → C) (t : C) := {e | ∃ j, c j = t ∧ e ∈ b j}

structure Cycles [Fintype E] (U : Space E) (b : J → Set E) (c : J → C) : Prop where
  sum : ∀ j, (b j).indicator (1 : Bits E) ∈ dual U
  apart : ∀ i j, i ≠ j → c i = c j → Disjoint (b i) (b j)
  flat : ∀ j, ∀ z ∈ dual U, support z ⊆ zone b c (c j) →
    ∀ e ∈ b j, ∀ f ∈ b j, z e = z f

def Detect : Prop :=
  ∀ {E J C : Type} [Fintype E] (U : Space E) (b : J → Set E) (c : J → C),
    Cycles U b c → Detects U b c

def Lift : Prop :=
  ∀ {E I J C : Type} [Fintype E] [Fintype I] (U : Space E) (b : J → Set I) (c : J → C)
    (f : I → E), Injective f → Cycles (copies U f) b c → Cycles U (fun j ↦ f '' b j) c

def Series : Prop :=
  ∀ {E I J C : Type} [Fintype E] [Fintype I] (U : Space E) (W : Space I)
    (b : J → Set I) (c : J → C) (f : E → I), Surjective f → dual U = copies (dual W) f →
      Cycles W b c → Cycles U (fun j ↦ f ⁻¹' b j) c

end GroupOptimization.GeneralDeltaIP.Brick
