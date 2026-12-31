import GeneralDeltaChallenges.Collective
import GeneralDeltaChallenges.GainHull

/-!
# The gain width of a TU cone

Failure of the width condition forces a nonzero integral form to
vanish after a bounded number of zero pins. With enough width, small
lifts give a word detecting each nonzero form even after imposing
the specified congruence.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

def NarrowPins : Prop :=
  ∀ {N h r K : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    Fits TUFamily T → ¬ Wide (sites T W univ 1) (K : ℝ) →
      ∃ (a : Fin r → ℤ) (S : Finset (Fin N)), a ≠ 0 ∧ S.card ≤ 2*K ∧
        ∀ x, Cone T (univ \ S) x → realGain a ⬝ᵥ (realMatrix W *ᵥ x) = 0

def Detects : Prop :=
  ∀ r d M : ℕ, 0 < d → 0 < M → ∃ K : ℕ, ∀ {N h : ℕ}
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    Fits TUFamily T → Frame T W d → Wide (sites T W univ 1) (K : ℝ) →
    ∀ a : Fin r → ℤ, a ≠ 0 → ∃ x : Fin N → ℤ,
      (∀ i, x i = 0 ∨ x i = 1) ∧ T *ᵥ x = 0 ∧
      (∀ j, (M : ℤ) ∣ (W *ᵥ x) j) ∧ a ⬝ᵥ (W *ᵥ x) ≠ 0

end GroupOptimization.GeneralDeltaIP.Gain
