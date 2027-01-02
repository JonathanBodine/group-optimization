import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

/-- Equation (10.1) (Rank loss). Each dimension lost on projecting the binary
reduction contributes another factor of two to the product of the two ratios. -/
theorem rankLossProduct {E : Type} [Fintype E] (L : RationalSpace E) (X : Set E) :
    2 ^ (finrank ℚ (proj L X) - finrank (ZMod 2) (proj (bin L) X)) *
      μ (proj L X) * μ (sect L Xᶜ) ≤ μ L := by
  suffices ∀ (Y : Set E) [Fintype Y], Y = Xᶜᶜ →
      2 ^ (finrank ℚ (proj L Y) - finrank (ZMod 2) (proj (bin L) Y)) *
        μ (proj L Y) * μ (sect L Xᶜ) ≤ μ L from this X (compl_compl X).symm
  intro Y _ h
  subst Y
  exact Shared.Saturation.rank_loss_pow_mul_rho_project_mul_section_le L Xᶜ

end GroupOptimization.DeltaModularIP
end
