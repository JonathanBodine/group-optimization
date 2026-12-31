import GeneralDeltaChallenges.OddCode
import GeneralDeltaIP.ForestParentCode.Results

/-! # Advancing the first row with an even denominator -/

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open GroupSFM GroupSFM.Machine
open scoped Classical

theorem advanceCode_of (table : LookUp) : AdvanceCode := by
  intro Ω E r n I A D keys data bounded
  have masks : SP E (fun i ↦ Value.vec (r i) fun j ↦ .mask (options (A i) j)) := by
    refine data.len.vec fun _ l j ↦ ?_
    have row := (data.pull l).get (i := fun i ↦ i.2) j
    refine row.len.mask fun F k t ↦ ?_
    have flag := table (values D) ((row.pull k).entry t)
      (fun i ↦ bounded i.1.1 i.1.2 i.2) (fun q ↦ if bad q then 1 else 0)
    exact (flag.eqQ (Run.oneQ F)).iff fun _ ↦ by simp [options]
  have active : SP E (fun i ↦ .mask (rows (A i))) := by
    refine masks.len.mask fun _ l j ↦ ?_
    have mask := (masks.pull l).get (i := fun i ↦ i.2) j
    have hit := mask.len.any (R := fun (i : Steps r) t ↦ t ∈ options (A i.1) i.2)
      fun _ k t ↦ (mask.pull k).mem t
    exact hit.iff fun _ ↦ by
      rw [rows,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
      rfl
  have first := StarCode.stepCode active.len.empty active
  refine keys.len.vec fun _ l j ↦ ?_
  have old := (keys.pull l).get (i := fun i ↦ i.2) j
  have mask := (masks.pull l).get (i := fun i ↦ i.2) j
  refine (((first.pull l).mem j).ite (ForestCode.preferCode old mask) old).congr fun _ ↦ ?_
  unfold advance
  split <;> rfl

end GroupOptimization.GeneralDeltaIP.OddPivot
