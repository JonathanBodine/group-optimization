import GeneralDeltaChallenges.WallSteps
import GeneralDeltaChallenges.ExcludedRoute

/-! # Passing between fixed thresholds and arbitrarily large instances -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Device GroupOptimization.GeneralDeltaIP.Flag

variable {E M I : Type} {U : Space E} {V : Space M}
    {k h b i q n m : ℕ} {g : ℕ → ℕ}

/-- A test with its own finite label set. -/
structure Trial (D p : ℕ) (g : ℕ → ℕ) (i : ℕ) where
  E : Type
  finite : Fintype E
  L : Submodule ℚ (E → ℚ)
  good : @Test E finite D p g L
  patch : Patch (modTwo L) i

def Often (P : Pattern) :=
  ∀ D p g, Settings D p g → ∀ a : ∀ i, Trial D p g i, ∃ h : ℕ, ∀ r j : ℕ, ∃ i ≥ j,
    letI := (a i).finite
    ∃ (M : Type) (_ : Fintype M) (V W : Space M),
      Step (modTwo (a i).L) V h ∧ distance V W ≤ h ∧ P W r

def Thresholds : Prop := ∀ P : Pattern, Start (@P) ↔ Often (@P)

def CrossingDistance : Prop := Crossing → BoundedDistance

def CrossingRoute : Prop := Crossing → Pricing.Remaining → GeneralDelta

def PatternRoute : Prop :=
  ∀ P : Pattern, Often (@P) → Finish (@P) → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.Wall
