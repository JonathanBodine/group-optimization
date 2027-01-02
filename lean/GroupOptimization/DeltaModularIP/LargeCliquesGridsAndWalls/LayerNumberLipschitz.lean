import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.LipschitzBound
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

/-! ### Statements in paper order -/

/-- Equation (7.1), Lipschitz bound for the layer number. Its change is at
most the symmetric distance, which is at most twice the distance. -/
theorem layerNumberLipschitz {E : Type} [Fintype E] (V V' : BinarySpace E) :
    ((layers V : ℤ) - layers V').natAbs ≤ dsym V V' ∧ dsym V V' ≤ 2 * dist V V' := by
  obtain ⟨change,cost,_⟩ := lipschitzBound V V'
  rw [abs_le] at change
  exact ⟨by omega,cost⟩

end GroupOptimization.DeltaModularIP
end
