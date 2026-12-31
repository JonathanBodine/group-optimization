import GeneralDeltaChallenges.Binary
import GeneralDeltaChallenges.Cap
import GeneralDeltaChallenges.Saturation

/-! # Bounded branch equations

For the branch step of f3643ab20b20508c we select exactly the rank of
the image of the comparison space modulo the input row space. Two
integral words agreeing on the original equations and the branch
equations then agree on every row of the comparison space.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Binary Module Matrix Saturation

def Branches : Prop :=
  ∀ {N D k : ℕ} (L R : Submodule ℚ (Fin N → ℚ)), Cap.rho R ≤ D → distance L R ≤ k →
    ∃ (j : ℕ) (P : Matrix (Fin j) (Fin N) ℤ),
      j ≤ k ∧ finrank ℚ L + j = finrank ℚ ↥(L ⊔ R) ∧
      (∀ i e, |P i e| ≤ ((D.factorial * D : ℕ) : ℤ)) ∧
      Cap.rowSpace P ≤ R ∧ L ⊔ Cap.rowSpace P = L ⊔ R ∧
      (∀ x : Fin N → ℤ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) →
        ∀ i, |(P *ᵥ x) i| ≤ ((N * (D.factorial * D) : ℕ) : ℤ)) ∧
      (∀ x y : Fin N → ℤ, x - y ∈ integralPoints (dual L) →
        P *ᵥ x = P *ᵥ y → x - y ∈ integralPoints (dual R))

end GroupOptimization.GeneralDeltaIP.Gain
