import GeneralDeltaChallenges.CenterPrice
import GeneralDeltaChallenges.FindDisplay
import GeneralDeltaChallenges.OverSpace
import GeneralDeltaChallenges.Sum

/-! # Decomposition at a cut of bounded order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Cut

variable {N : ℕ}

def mask (s : Fin N → Bool) := Value.vec N fun i ↦ .bit (s i)

def shore (s : Fin N → Bool) (d : Bool) := {i | s i = d}

def separate (X : Submodule ℚ (Fin N → ℚ)) (s : Fin N → Bool) :=
  let S := shore s false
  Binary.cutSum S (Binary.project X S) (Binary.project X Sᶜ)

/-- The comparison spans each projection independently. -/
def Separate : Prop :=
  ∀ {N : ℕ} (X : Submodule ℚ (Fin N → ℚ)) (s : Fin N → Bool),
    X ≤ separate X s ∧
    Binary.distance X (separate X s) = Binary.cutOrder X (shore s false) ∧
    rho (separate X s) = rho (Binary.project X (shore s false)) *
      rho (Binary.project X (shore s true))

/-- Each hypothesis is a promise. Only the mask is additional input. -/
def supplied (C a k : ℕ) : Encoding := fun _ X z ↦
  d₂ X ≤ a ∧ ∃ s, z = mask s ∧ Binary.cutOrder X (shore s false) ≤ k ∧
    ∀ d, rho (Binary.project X (shore s d)) ≤ C

def privateCut (a k : ℕ) : Encoding := fun _ X z ↦
  d₂ X ≤ a ∧ ∃ s, z = mask s ∧ Binary.cutOrder X (shore s false) ≤ k ∧
    ∀ d, 1 < rho (Binary.sectionSpace X (shore s d))

def bound (D C : ℕ) := max D (C * C)

def limited (C : ℕ) (P : Encoding) : Encoding := fun n X z ↦ rho X ≤ C ∧ P n X z

def pair (C b : ℕ) := productDisplay (limited C (closeDisplay b)) (limited C (closeDisplay b)) C

def Make : Prop :=
  ∀ D C a k, ConvertAt (supplied C a k)
    (nearby true (pair C (a + Nat.log 2 D)) (bound D C) k) D

def Price : Prop :=
  ∀ D C g a k, 0 < D → BasePricingAt (closeDisplay (a + Nat.log 2 D)) C g →
    BasePricingAt (supplied C a k) D g

def Halve : Prop :=
  ∀ D g a k, 0 < D → BasePricingAt (closeDisplay (a + Nat.log 2 D)) (D / 2) g →
    BasePricingAt (privateCut a k) D g

end Cut

end GroupOptimization.GeneralDeltaIP.Gain
