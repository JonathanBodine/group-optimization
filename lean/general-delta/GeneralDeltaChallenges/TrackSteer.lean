import GeneralDeltaChallenges.TrackMesh

/-! # Directing the ordered lanes to prescribed pairs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

def Gap (x y d : ℕ) := x+d ≤ y ∨ y+d ≤ x

def Spaced (v : R → ℕ) (k : ℕ) :=
  ∀ i j, i ≠ j → Gap (v i) (v j) k

def Steer : Prop :=
  ∀ {R : Type} [Fintype R] (m n p : ℕ) (u v w : R → ℕ),
    p ≤ m → (∀ i, p ≤ u i ∧ u i + p ≤ m ∧ v i ≤ n ∧ w i < p) →
    Spaced v (2*p + 2) →
    ∃ f, Bands m n p f ∧ ∀ i, f (u i) (v i) = w i ∧ f (u i + 1) (v i) = w i + 1

end GroupOptimization.GeneralDeltaIP.Tracks
