import GeneralDeltaChallenges.CliqueExclusion
import GeneralDeltaIP.SignedThin.Results
import GeneralDeltaIP.CliqueChooseArms.Results
import GeneralDeltaIP.CliqueArmPattern.Results
import GeneralDeltaIP.CliqueDoubledCycle.Results
import GeneralDeltaIP.CliqueCycleStar.Results

/-! # From a matching of additional odd edges to a pattern on the links -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

theorem extraPattern : ExtraPattern := by
  intro M C _ T R n all large
  obtain ⟨p,H,B,sub,simple⟩ := thinExtra _ n large
  obtain ⟨w,r,hw,data⟩ := chooseArms T R all p H B sub simple
  obtain ⟨J,q,pat⟩ := armPattern T H p B w r simple data
  exact ⟨w,r,hw,data.roots,_,J,q,_,pat⟩

theorem noDoubles : NoDoubles := noDoubles_of_cycle doubleToCycle

end GroupOptimization.GeneralDeltaIP.Clique
