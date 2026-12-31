import GeneralDeltaChallenges.Readings
import GeneralDeltaChallenges.Saturation

/-! # Detecting lost rank with integral linear functionals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

/-- Integer functionals vanish on one section but realize all residues
on points with even entries outside the section. -/
def Detect : Prop :=
  ∀ {N p : ℕ} (L : Submodule ℚ (Fin N → ℚ)) (S : Set (Fin N))
    (F : Matrix (Fin p) (Fin N) ℤ),
    (∀ z ∈ Saturation.integralPoints L, (∀ i ∉ S, z i = 0) → F *ᵥ z = 0) →
    (∀ b : Fin p → ℤ, ∃ z ∈ Saturation.integralPoints L,
      (∀ i ∉ S, Even (z i)) ∧ F *ᵥ z = b) → 2 ^ p ≤ rho L

end GroupOptimization.GeneralDeltaIP.Gain
