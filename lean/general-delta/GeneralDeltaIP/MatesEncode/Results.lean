import GeneralDeltaIP.MatesEncode.Basic
import GeneralDeltaIP.MatesDescribe.Results
import GeneralDeltaIP.MatesReps.Results

/-! # Bounded data for every matched path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem encode : Encode := by
  intro S T _ _ n k P M size
  have small := (defectSize P M).trans (Nat.mul_le_mul_right _ size)
  obtain ⟨f,all,zero⟩ := representatives P M small
  obtain ⟨w,skip,desc⟩ := describe P M small
  exact ⟨_,buildBook P M w f skip desc all zero⟩

end GroupOptimization.GeneralDeltaIP.Mates
