import GeneralDeltaChallenges.ForestStitch
import GeneralDeltaIP.ForestCombine.Results
import GeneralDeltaIP.ForestPatch.Results
import GeneralDeltaIP.ForestComplete.Results

/-! # Stitching the merged forest chart to the last local chart -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open ForestLift StarRepair Binary
open scoped Classical

theorem stitch_of (haveViews : Views) : Stitch := by
  intro N m d k a z L cap close A X atlas T P sector
  obtain ⟨w,F,common⟩ := haveViews a z L cap close atlas sector
  obtain ⟨fixed,bound⟩ := merge T w sector.valid sector.root sector.links _ F common
  have other := near a z L cap close (removed A) _ (atlas.signs 3) Pᶜ
    (inside_on (atlas.inside 3) sector.rest)
  rw [restricted] at other
  obtain ⟨sign,eq⟩ := patch_sides sector.split ((sector.mark _).mp fixed)
    (signed_on (atlas.signs 3) Pᶜ) (stitch a z A X T P)
    (fun _ e ↦ ite_eq_left e.property) (fun _ e ↦ ite_eq_right e.property)
  refine ⟨sign,?_⟩
  rw [eq]
  apply (combine _ _ _ _).trans
  exact Nat.add_le_add ((thinCut a z L cap close _ _ sector.split).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ atlas.total) _))
    (Nat.add_le_add (Nat.mul_le_mul_left _ bound)
      (Nat.mul_le_mul_left _ (other.trans (Nat.add_le_add_left atlas.total _))))

end GroupOptimization.GeneralDeltaIP.ForestCode
