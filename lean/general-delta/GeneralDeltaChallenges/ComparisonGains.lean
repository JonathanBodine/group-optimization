import GeneralDeltaChallenges.GainRows
import GeneralDeltaChallenges.Halving
import GeneralDeltaChallenges.Intersection

/-! # Comparison gains for nearby rational spaces

The extension step of f3643ab20b20508c. The comparison equations retain
a supplied basis of the saturated lattice. A common bound on their full
minors and those of the extension also gives the factorial multiplier
for the gain lattice.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Saturation Binary

def ComparisonGains : Prop :=
  ∀ {N h D k : ℕ} (L R : Submodule ℚ (Fin N → ℚ)) (b : Basis (Fin h) ℤ (integralPoints R)),
    Cap.rho L ≤ D → Cap.rho R ≤ D → distance L R ≤ k →
    let T := Matrix.of fun i j => (b i).val j
    let C := (2 * k).choose k * D ^ 2
    ∃ r : ℕ, r ≤ k ∧ h + r = finrank ℚ ↥(L ⊔ R) ∧ ∃ W : Matrix (Fin r) (Fin N) ℤ,
      let d := C * D * C.factorial ^ r
      let A := fromRows T W
      0 < d ∧
      (∀ i j, |W i j| ≤ ((C.factorial * C : ℕ) : ℤ)) ∧
      Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row) = L ⊔ R ∧
      LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row ∧
      (∀ I, (T.submatrix id I).det.natAbs ≤ d) ∧
      (∀ J, (A.submatrix id J).det.natAbs ≤ d) ∧
      FullGains T W d

end GroupOptimization.GeneralDeltaIP.Gain
