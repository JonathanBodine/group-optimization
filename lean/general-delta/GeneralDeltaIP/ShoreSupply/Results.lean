import GeneralDeltaIP.ShoreBoth.Results
import GeneralDeltaIP.ShoreDual.Results
import GeneralDeltaIP.ShoreSmall.Results
import GeneralDeltaIP.ShoreDistrict.Results
import GeneralDeltaIP.ShoreDistrictCode.Results

/-! # From clean incident shores to a two-sided search -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupConstrainedIP Assembly Packing

private theorem exchange {E : Type} {i j : Fintype E}
    {Q : Submodule ℚ (E → ℚ)} {W : Submodule Bin (E → Bin)} :
    @exactSide E i Q W → @exactSide E j Q W := by
  rw [Subsingleton.elim i j]
  exact id
theorem supply : Supply := by
  intro n b k L W S home u v ready tags
  obtain ⟨part,region⟩ := districts home u v
  refine ⟨part,fun i ↦ ?_⟩
  rcases region i with empty | ⟨_,single⟩ | ⟨j,inc,eq⟩
  · rw [empty]
    exact small L _ (by simp)
  · rw [single]
    exact small L _ (by simp)
  rw [eq]
  let X := shore S home u j
  have fit : clean L W (↑X) := ready j inc
  have proj := (segmentScore L W X false).2.mpr (exchange fit.1)
  have sect := (segmentScore L W X true).2.mpr (exchange fit.2)
  refine ⟨Submodule.map_mono (sectionSpace_le_project L (↑X)),sect.1,proj.1,?_⟩
  rw [sect.2,proj.2]
  exact tags j inc

theorem both : Both := bothOf promisingDual

end GroupOptimization.GeneralDeltaIP.Shore
