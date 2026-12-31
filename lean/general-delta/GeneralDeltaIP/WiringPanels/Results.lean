import GeneralDeltaIP.WiringCopies.Results
import GeneralDeltaIP.WiringGap.Results
import GeneralDeltaIP.WiringLocal.Results
import GeneralDeltaIP.WiringMatching.Results
import GeneralDeltaIP.WiringMerge.Results
import GeneralDeltaIP.WiringPermute.Results
import GeneralDeltaIP.WiringRelocate.Results
import GeneralDeltaIP.WiringSmall.Results

/-! # Realizing panels with a bounded number of pinned labels -/

namespace GroupOptimization.GeneralDeltaIP.Wiring

theorem relocate : Relocate := relocateOf copies

theorem permute : Permute := permuteOf relocate

theorem localChecks : LocalChecks := localChecksOf localCheck

theorem merge : Merge := mergeOf copies

theorem smallPanel : SmallPanel := smallPanelOf matching localChecks

theorem panels : Panels := by
  intro n k U room swap D pins
  have route : arbitrary U (3*k+2) := permute U swap
  induction D using WellFounded.induction (measure (fun D : Anchors.Panel n ↦ D.bulk.ncard)).wf with
  | h D ih =>
    by_cases large : 2 * (D.pins.ncard + 1) < D.bulk.ncard
    · obtain ⟨t,i,j,g⟩ := findGap D large
      apply merge U D t i j g
      refine ih (omitEnd D (j,t)) ?_ pins
      change (D.bulk \ {(j,t)}).ncard < D.bulk.ncard
      exact Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun sub ↦ (sub g.2.2.1).2 rfl⟩
    apply smallPanel U room route D
    exact (Set.ncard_union_le _ _).trans (by omega)

end GroupOptimization.GeneralDeltaIP.Wiring
