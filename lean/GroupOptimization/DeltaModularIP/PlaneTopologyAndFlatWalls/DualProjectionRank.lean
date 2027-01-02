import Challenges.DeltaModularIP.Shared.Disks
import GraphMinor.Compute.SpecsCrossingReductionProved
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Order.Ideal
import Mathlib.Topology.Compactness.Lindelof

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

/-- Appendix D.7 (F4), Dual projection. Orthogonality exchanges projection
and section, and the dual projection rank is |Y| − dim V + r_V(Yᶜ). -/
theorem dualProjectionRank {E : Type} [Fintype E] (V : BinarySpace E) (Y : Set E) :
    dual (proj V Y) = sect (dual V) Y ∧
    rankOn (dual V) Y + finrank (ZMod 2) V = Y.ncard + rankOn V Yᶜ := by
  refine ⟨Shared.Binary.dual_project V Y, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact Shared.Binary.finrank_project_dual_add_finrank V Y

end GroupOptimization.DeltaModularIP
end
