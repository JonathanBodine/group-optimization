import GeneralDeltaChallenges.PerturbWeights

/-! # A separating objective on the doubled box -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Box

variable {n : ℕ}

def base (k : ℕ) : ℤ := 4 * (k : ℤ) + 3

def tilt (k : ℕ) (w : Fin n → ℤ) (i : Fin n) :=
  base k ^ n * w i + base k ^ i.val

def restricts (k : ℕ) (x : Fin n → ℤ) := ∀ i, |x i| ≤ 2 * (k : ℤ)

def separates (k : ℕ) (w : Fin n → ℤ) :=
  ∀ x y : Fin n → ℤ, restricts k x → restricts k y → w ⬝ᵥ x = w ⬝ᵥ y → x = y

def GridDigits : Prop :=
  ∀ {n : ℕ} (k : ℕ) (w : Fin n → ℤ), separates k (tilt k w) ∧
    ∀ x y, restricts k x → restricts k y → w ⬝ᵥ x < w ⬝ᵥ y →
      tilt k w ⬝ᵥ x < tilt k w ⬝ᵥ y

end Box

end GroupOptimization.GeneralDeltaIP.Stable
