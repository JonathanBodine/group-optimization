import GeneralDeltaIP.ShortGaps.Windows
import GeneralDeltaIP.ShortGaps.Diameter

/-! # The bounded chain of safe thresholds and its useful pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open CutSystem

theorem gapReduction : GapReduction := by
  intro cover safe q L
  obtain ⟨R,C,rpos,cpos,represent⟩ := cover q L
  obtain ⟨B,bpos,choose_safe⟩ := safe q L
  let W := 2*R+2*B+1
  have : 0 < W := by unfold W; positivity
  refine ⟨2*(2*q)+2,4*W+R+C*W,by positivity,?_⟩
  intro G V I _ _ _ _ _ card D test H _ S w ok nn locality
  obtain ⟨h,A,height,small,near,comp,far⟩ := represent card D test S w ok nn locality
  obtain ⟨F,size,chain,around⟩ := windows (choose_safe card D test h height) near
  exact ⟨F, by omega, chain, fun _ _ gap _ _ hx hy ↦
    diameter around gap nn cpos comp far hx hy⟩

end GroupOptimization.GeneralDeltaIP.Packing
