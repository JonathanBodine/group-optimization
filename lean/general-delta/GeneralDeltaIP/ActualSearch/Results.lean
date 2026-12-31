import GeneralDeltaChallenges.ActualSearch
import GeneralDeltaIP.ActualConvert.Results
import GeneralDeltaIP.ForestProgram.Results
import GeneralDeltaIP.ForestSectorCode.Results
import GeneralDeltaIP.StarMachine.Results
import GeneralDeltaIP.ActualLift.Results
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-! # Computing the preliminary signed readings on the original vertices -/

namespace GroupOptimization.GeneralDeltaIP.Actual

open Matrix Binary Cap Saturation Gain.Reading GroupSFM GroupSFM.Machine StarRepair Subdivision
open scoped Classical

theorem findSigned : FindSigned := by
  intro D k Ω E N m r _ H a z src cap close
  let c := D * budget D k
  let S := fun i ↦ StarCode.sequence (H i) (a i) (z i) c 4
  let X := fun i ↦ StarCode.charts (H i) (a i) (z i) (S i)
  have atlas (i : Ω) : Atlas (Cap.rowSpace (H i)) (a i) (z i) (S i) (X i) c :=
    StarCode.charts_ok (H i) (a i) (z i) (cap i) (close i) 4
  have built := StarCode.buildCharts c 4 src
  have masks := fun j ↦ (built.2 j).1
  have charts := fun j ↦ (built.2 j).2
  obtain ⟨T,P,known,edges,sector⟩ := ForestCode.sectorCode src masks (fun i ↦ (atlas i).apart)
  let M := fun i ↦ ForestCode.stitch (a i) (z i) (S i) (X i) (T i) (P i)
  have compiled : SP E (fun i ↦ StarCode.makeChart (M i)) :=
    ForestCode.stitchCode src masks charts known edges
  have result (i) := ForestCode.stitch_ok (a i) (z i) (Cap.rowSpace (H i))
    (cap i) (close i) (atlas i) (sector i)
  choose A simple hit space err col using fun i ↦
    realize (a i) (z i) (removed (S i)) (M i) (result i).1
  refine ⟨A,?_,?_⟩
  · have columns : SP E (fun i ↦ .mat (overQ (A i))ᵀ) := by
      refine compiled.congr fun i ↦ ?_
      rw [← col i]
      rfl
    exact src.fst.both (columns.transposed src.snd.snd.fst.len)
  intro i
  have near : distance (Cap.rowSpace (H i)) (readings ℚ (A i)) ≤ ForestLift.editBound D k := by
    rw [space i]
    exact (result i).2
  have cmp := (distance_triangle (modTwo (Cap.rowSpace (H i))) (tension (ZMod 2) (a i) (z i))
    (readings (ZMod 2) (A i))).trans (Nat.add_le_add (close i) ((distance_comm _ _).trans_le
      ((err i).trans (atlas i).total)))
  exact ⟨simple i,near,compareRanks _ _ (cap i) near cmp,removed (S i),hit i⟩

end GroupOptimization.GeneralDeltaIP.Actual
