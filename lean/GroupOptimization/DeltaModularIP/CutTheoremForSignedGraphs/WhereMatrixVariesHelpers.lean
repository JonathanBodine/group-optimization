import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Definitions
import GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence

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
open private GainGraphs.independent_column_selection from GroupOptimization.EP.CharacterCut

theorem whereMatrixVaries_aux_ind [Field K] [Fintype I]
    (W : Submodule K (I → K)) (u v x y : I → K) (hu : Equality.Kills W u)
    (hv : Equality.Kills W v)
    (h : (x ⬝ᵥ u) * (y ⬝ᵥ v) - (y ⬝ᵥ u) * (x ⬝ᵥ v) ≠ 0) :
    Equality.Independent W x y := by
  intro r s mem
  have a := hu _ mem
  have b := hv _ mem
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul] at a b
  constructor
  · apply mul_right_cancel₀ h
    linear_combination (y ⬝ᵥ v)*a - (y ⬝ᵥ u)*b
  · apply mul_right_cancel₀ h
    linear_combination (x ⬝ᵥ u)*b - (x ⬝ᵥ v)*a

end GroupOptimization.DeltaModularIP.Cut
end
