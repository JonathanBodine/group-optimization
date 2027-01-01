import GeneralDeltaChallenges.Residual

/-! # Proposition 7.5, transfer to the zero-residue word hull -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Matrix Finset

def continuousGains {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ) : Set (Fin r → ℝ) :=
  {v | ∃ x : Fin N → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = v}

/-- The uniform threshold form of width tending to infinity. In
`BoundedStack`, the nonvanishing full minor says exactly that the
gain rank on the real kernel is r and that T has full row rank. -/
def WidthTransfer : Prop :=
  ∀ r d Q : ℕ, 0 < r → 0 < d → 0 < Q → ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
    ∀ K : ℝ, 0 < K → ∃ H : ℝ, 0 < H ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), BoundedStack T W d →
      (∃ y, realMatrix T *ᵥ y = 0 ∧ ∀ i, δ ≤ y i ∧ y i ≤ 1-δ) →
      Wide (continuousGains T W) H → Wide (convexHull ℝ (sites T W univ Q)) K

end GroupOptimization.GeneralDeltaIP.Paper.S7
