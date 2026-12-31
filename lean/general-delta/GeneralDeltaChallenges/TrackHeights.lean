import GeneralDeltaChallenges.TrackTents

/-! # Placing distinct marks at separated heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

def Offset : Prop :=
  ∀ {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ),
    ∃ t : R → ℕ, (∀ i, 1 ≤ t i ∧ t i ≤ 1 + Fintype.card R * d) ∧
      Spaced (fun i ↦ v i + t i) d

def peak (h d : ℕ) := 8*(1+h*d)+4

def Heights : Prop :=
  ∀ {R : Type} [Fintype R] (h m n p d : ℕ) (u v : R → ℕ), Fintype.card R ≤ h →
    8*(p+peak h d)+4 ≤ n →
    (∀ i, 8*(peak h d+1) ≤ v i ∧ v i + 8*(peak h d+1) ≤ 8*p) →
    Spread u v (peak h d + 2) →
      ∃ f w, Bands n m p f ∧ Spaced w d ∧
      ∀ i, 0 < w i ∧ w i ≤ p ∧
        ∀ x y, within 1 x y (u i) (v i) → f y x = w i

end GroupOptimization.GeneralDeltaIP.Tracks
