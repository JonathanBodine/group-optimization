import GeneralDeltaChallenges.Frame
import GeneralDeltaChallenges.GainHull

/-!
# Support estimates for a class of small lifts

The estimate applies to a face after half of the guaranteed lower
margin has been spent on a perturbation. It is stated for all real
objectives on the original coordinates, independently of the choice
of gains or residues.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N))

def ScaledFace (d C : ℕ) : Prop :=
  ∀ (y : Fin N → ℝ), On F y → (∀ i ∈ F, fraction d ≤ y i ∧ y i ≤ 1) →
    realMatrix T *ᵥ y = 0 → ∀ c : Fin N → ℝ, ∃ z : Fin N → ℤ,
      On F z ∧ (∀ i, z i = 0 ∨ z i = 1) ∧ T *ᵥ z = 0 ∧
        c ⬝ᵥ y ≤ (C : ℝ) * (c ⬝ᵥ realGain z)

def ScaledRecovery : Prop :=
  ∀ r d B C : ℕ, 0 < r → 0 < d → 0 < B → 0 < C →
    ∃ K : ℝ, 0 < K ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), Frame T W d → Splits T W B →
      ∀ F : Finset (Fin N), ScaledFace T F d C →
      Wide (sites T W F (modulus r 1 B d)) K →
      ∀ (x : Fin N → ℝ) (p : Fin r → ℤ), InFace T F d x →
        realMatrix W *ᵥ x = (C : ℝ) • realGain (((modulus r 1 B d) : ℤ) • p) →
        WordGain T W F (((modulus r 1 B d) : ℤ) • p)

end GroupOptimization.GeneralDeltaIP.Gain
