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

/-- Appendix D.7 (F1), Splits and components. Orthogonal complementation
preserves splits and components. Projection and section preserve restricted
splits, so their components refine the old ones. -/
theorem splitsAndComponents {E : Type} [Fintype E] (V : BinarySpace E) :
    (∀ Y, Splits V Y → Splits (dual V) Y ∧ ∀ D : Set E,
      Splits (proj V D) (Subtype.val ⁻¹' Y) ∧ Splits (sect V D) (Subtype.val ⁻¹' Y)) ∧
    (∀ e f, Together V e f ↔ Together (dual V) e f) ∧
    ∀ (D : Set E) (e f : D), Together (proj V D) e f ∨ Together (sect V D) e f →
      Together V e.val f.val := by
  have dualSplit (Y : Set E) : Splits (dual V) Y ↔ Splits V Y := by
    rw [Splits, Splits, conn_eq, conn_eq, dual_eq, Shared.Binary.cutOrder_dual]
  have restrictSplit (Y : Set E) (hy : Splits V Y) (D : Set E) :
      Splits (proj V D) (Subtype.val ⁻¹' Y) ∧ Splits (sect V D) (Subtype.val ⁻¹' Y) := by
    rw [Splits, conn_eq] at hy
    rw [Splits, Splits, conn_eq, conn_eq, proj_eq, sect_eq]
    exact ⟨Nat.eq_zero_of_le_zero ((Shared.Binary.cutOrder_project_le V D Y).trans_eq hy),
      Nat.eq_zero_of_le_zero ((Shared.Binary.cutOrder_section_le V D Y).trans_eq hy)⟩
  refine ⟨fun Y hy ↦ ⟨(dualSplit Y).mpr hy, restrictSplit Y hy⟩, ?_, ?_⟩
  · intro e f
    exact ⟨fun h Y hy ↦ h Y ((dualSplit Y).mp hy), fun h Y hy ↦ h Y ((dualSplit Y).mpr hy)⟩
  rintro D e f (hp | hs) Y hy
  · exact hp _ (restrictSplit Y hy D).1
  · exact hs _ (restrictSplit Y hy D).2

end GroupOptimization.DeltaModularIP
end
