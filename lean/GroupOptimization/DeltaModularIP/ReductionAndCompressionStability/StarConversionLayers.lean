import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions
import GroupOptimization.DeltaModularIP.Shared.Device.StarSlots

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Claim B.O (Star conversion keeps nonregular layers). In the proof of
Theorem 6.11(1), the three distinct coordinates form a star of X. Replacing
them by their pair sums cannot increase the layer number. -/
theorem starConversionLayers [Fintype E] (X : BinarySpace E) (s : Fin 3 → E)
    (distinct : Injective s) (star : starVector s ∈ X) :
    layers (X.map (pairSum s)) ≤ layers X := by
  exact Shared.Device.starFlags X s distinct star

end GroupOptimization.DeltaModularIP.Reduction
end
