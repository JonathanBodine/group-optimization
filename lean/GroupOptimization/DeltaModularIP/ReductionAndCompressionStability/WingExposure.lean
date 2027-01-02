import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions
import GroupOptimization.DeltaModularIP.Shared.Wing.Merge

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Claim B.I (Wing exposure). In the order-two case of Lemma B.10, V is
three-connected and small designates the small shores. A wing with at least
four elements admits a private basis exposing all three directions. -/
theorem wingExposure [Fintype E] (V : BinarySpace E) (small : Set E → Prop)
    (_hs : Designation V 2 small) (hc : ThreeConnected V)
    (Z : Set E) (hZ : Wing V small Z) (hsize : 4 ≤ Nat.card Z) :
    ∃ J ⊆ Z, PrivateBasis V Z J ∧ Representatives (cleared V J) Z Z := by
  exact Shared.Wing.exposure V Z ((three_iff _).mp hc)
    ⟨hZ.2.1, (conn_eq V Z).symm.trans hZ.2.2.1, hZ.2.2.2⟩ hsize

end GroupOptimization.DeltaModularIP.Reduction
end
