import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Matchings
import GroupOptimization.DeltaModularIP.Shared.Flow.Tariff

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut

theorem characterSumsOfPfaffians_aux_inverse [Fintype V] [Fintype E] [Fintype R]
    [AddCommGroup G] [Fintype G] (H : PortGraph V E R G) (χ : AddChar G ℂ) :
    IsUnit (H.T χ).det ∧ ((H.T χ)⁻¹)ᵀ = -(H.T χ)⁻¹ := by
  let : LinearOrder (Node E R) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hu := isUnit_iff_ne_zero.mpr ((matchings H ∅).2.2.2.1 χ).2
  exact ⟨hu,Equality.skew_inverse _ (characterSumsOfPfaffians_aux_skew H χ) hu⟩

end GroupOptimization.DeltaModularIP.Cut
end
