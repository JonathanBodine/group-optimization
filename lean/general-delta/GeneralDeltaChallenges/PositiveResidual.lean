import GeneralDeltaChallenges.LiftBox

/-!
# The one-sided residual estimate for a TU kernel

Only an upper bound on the price over the nonnegative unit box is
given. Pinning the positive residual entries to zero forces that
price to be nonpositive on the whole nonnegative cone.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

def PositiveResidual : Prop :=
  ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), T.IsTotallyUnimodular →
    ∀ (c : Fin N → ℤ) (K : ℕ),
      (∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → realMatrix T *ᵥ x = 0 →
        realGain c ⬝ᵥ x ≤ (K : ℝ)) →
      ∃ S : Finset (Fin N), S.card ≤ K ∧
        ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) → realMatrix T *ᵥ x = 0 →
          (∀ i ∈ S, x i = 0) → realGain c ⬝ᵥ x ≤ 0

end GroupOptimization.GeneralDeltaIP.Gain
