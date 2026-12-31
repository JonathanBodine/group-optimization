import GeneralDeltaChallenges.Cap
import GeneralDeltaChallenges.Schur

/-! # Rational displays and primitive minor spectra

The finite replacement argument of c9bda9ed600fb6d0 compares sets of
absolute full minors of rational matrices. It permits a different number
of private rows and columns on the two sides of a replacement.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Display

open Schur Cap

def space {r E : Type} (M : Matrix r E ℚ) : Submodule ℚ (E → ℚ) :=
  Submodule.span ℚ (Set.range M.row)

def ratio (D : ℕ) : Set ℚ :=
  {d | ∃ a b : ℕ, 0 < a ∧ a ≤ D ∧ 0 < b ∧ b ≤ D ∧ d = (a : ℚ) / b}

/-- Absolute full minors determine the spectrum on full-row-rank displays.
A unit minor fixes the scale, giving a finite set of possible magnitudes. -/
def Invariance : Prop :=
  (∀ {r s E F : Type} [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
      [Fintype E] [Fintype F] (M : Matrix r E ℚ) (N : Matrix s F ℚ),
      magnitudes M = magnitudes N → (magnitudes M).Nonempty →
      spectrum (space M) = spectrum (space N) ∧ rho (space M) = rho (space N)) ∧
    (∀ D, (ratio D).Finite) ∧
    (∀ {r E : Type} [Fintype r] [DecidableEq r] [Fintype E] (M : Matrix r E ℚ) (D : ℕ),
      1 ∈ magnitudes M → AtMost (space M) D → magnitudes M ⊆ ratio D) ∧
    (∀ {r E : Type} [Fintype r] [DecidableEq r] [Fintype E] (M : Matrix r E ℚ),
      1 ∈ magnitudes M → AtMost (space M) 1 → magnitudes M = {1})

end GroupOptimization.GeneralDeltaIP.Display
