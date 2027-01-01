import GeneralDeltaChallenges.GainHull
import GeneralDeltaChallenges.Paper7Interpolation

/-! # Lemma 7.3, elementary flatness and interior residue attainment -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Matrix

def flatConstant (r : ℕ) : ℝ := ((4 : ℝ)^r - 1) / 3

def RationalPoints {r : ℕ} (S : Set (Fin r → ℝ)) : Prop :=
  ∀ x ∈ S, ∀ j, ∃ q : ℚ, (q : ℝ) = x j

/-- Part 1. Testing a linear width on the generators of a finite
hull is equivalent to testing it on its convex hull. -/
def ElementaryFlat : Prop :=
  ∀ (r : ℕ) (S : Set (Fin r → ℝ)), S.Finite → S.Nonempty → RationalPoints S →
    Wide S (flatConstant r) → ∃ z : Fin r → ℤ, realGain z ∈ convexHull ℝ S

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

/-- Attainable gains WX, with the prescribed box, equations and label. -/
def attainable (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G) (l u : Fin N → ℤ) (f : Fin h → ℤ) (g : G) : Set (Fin r → ℤ) :=
  {z | ∃ x ∈ Set.Icc l u, T *ᵥ x = f ∧ label γ x = g ∧ W *ᵥ x = z}

def grid (t : Fin r → ℤ) (S : ℕ) : Set (Fin r → ℤ) :=
  {z | ∃ p : Fin r → ℤ, z = t + (S : ℤ) • p}

def cushion (P : Set (Fin r → ℝ)) (η : ℝ) : Set (Fin r → ℝ) :=
  {v | ∃ x ∈ P, ∃ y ∈ P, v = η • (x - y)}

/-- Part 2. The hypothesis uses the width of the points generating P. -/
def ResidueAttainment : Prop :=
  ∀ {N h r a B : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G), 0 < r → Fintype.card G ≤ a → 0 < B → Splits T W B →
    ∀ (l u : Fin N → ℤ) (f : Fin h → ℤ) (t : Fin r → ℤ) (g : G) (ℓ : ℕ),
    (∀ j, l j ≤ u j) → 0 < ℓ →
    let S := Paper.S7.period r a B
    let J := ℓ * S + S + 1
    let η := ((S : ℝ) + 1) / (ℓ * (S : ℝ))
    let A := attainable T W γ l u f g
    let R := realGain '' (A ∩ grid t S)
    let K := convexHull ℝ (realGain '' A)
    let P := convexHull ℝ R
    let C := cushion P η
    R.Nonempty → Wide R (S * (J : ℝ) * flatConstant r) →
      (∀ w ∈ K, ∃ y ∈ P, ∃ v ∈ C, w = y + v) ∧
      (∀ z ∈ grid t S, (∀ v ∈ C, realGain z + v ∈ K) → z ∈ A)

def FlatnessAndAttainment : Prop := ElementaryFlat ∧ ResidueAttainment

end GroupOptimization.GeneralDeltaIP.Paper.S7
