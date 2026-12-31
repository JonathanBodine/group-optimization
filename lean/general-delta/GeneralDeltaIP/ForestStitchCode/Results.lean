import GeneralDeltaChallenges.ForestStitch
import GeneralDeltaIP.ForestMergeCode.Results
import GeneralDeltaIP.ForestRepairCode.Results
import GeneralDeltaIP.ForestPick.Results
import GeneralDeltaIP.ForestFormCode.Results

/-! # Normalizing three views and stitching their merge to the fourth chart -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine
open scoped Classical

theorem mergeCode : MergeCode := mergeCode_of repairCode

theorem viewsCode : ViewsCode := by
  intro Ω E N m r H a z A X T P src masks charts forest sector
  have pivot := pivotCode src masks forest sector
  have normalized (j : View) := formCode src forest pivot (charts j.castSucc)
  exact ⟨src.snd.snd.fst,src.snd.snd.snd,onDomainCode src masks,
    fun j ↦ (normalized j).fst,fun j ↦ (normalized j).snd.fst,fun j ↦ (normalized j).snd.snd⟩

theorem stitchCode : StitchCode := by
  intro Ω E N m r H a z A X T P src masks charts forest sector
  have table := viewsCode src masks charts forest sector
  have merged := mergeCode forest table sector
  refine src.fst.vec fun _ l v ↦ ?_
  have row := (merged.pull l).get (i := fun i ↦ i.2) v
  have last := ((charts 3).pull l).get (i := fun i ↦ i.2) v
  refine (sector.len.pull l).vector fun _ k e ↦ ?_
  have inside := (sector.pull (k.trans l)).mem e
  refine (inside.ite ((row.pull k).entry e) ((last.pull k).entry e)).congr fun i ↦ ?_
  by_cases h : i.2 ∈ P i.1.1 <;> simp [stitch,h]

end GroupOptimization.GeneralDeltaIP.ForestCode
