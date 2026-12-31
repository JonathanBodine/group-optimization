import GeneralDeltaIP.BlockWidthLift.Results
import GeneralDeltaIP.BlockWidthCut.Results
import GeneralDeltaIP.BlockWidthCells.Results
import GeneralDeltaIP.QuotientRank.Results
import GeneralDeltaIP.QuotientFrame.Results
import GeneralDeltaIP.DeviceBack.Results

/-! # Transfer of branch-width on an interior collection of parts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BlockWidth

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Mark Grid

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {A B : Set M} {X Y : Set C} {b w : ℕ}

theorem restrict : Restrict := by
  intro E M C _ _ _ U V t s X b sizes same shapes
  apply transfer _ _ (within t X) (within s X) b (withinSize t X b sizes)
  · intro A
    rw [withinCut,withinCut]
    exact (same _ _ (disjoint_compl_right.mono Set.inter_subset_right
      Set.inter_subset_right)).le
  exact triangles _ _ (withinCells V s X shapes)

theorem onPieces : OnPieces := by
  intro E M C _ _ _ U t s f clean shows X b sizes
  have fr := QuotientDevice.frameOn U t s f clean shows
  have equal := (QuotientDevice.both U t s f shows).1
  apply restrict U _ t s X b sizes equal
  exact fun i ↦ (fr.shape i).mono (Submodule.map_mono (QuotientDevice.le_product U t))

end GroupOptimization.GeneralDeltaIP.BlockWidth
