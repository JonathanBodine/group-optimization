import GeneralDeltaIP.RepairMaximum.Results
import GeneralDeltaIP.RepairCount.Results
import GeneralDeltaIP.RepairVotes.Results
import GeneralDeltaIP.RepairBound.Results

/-! # Pin exchange and a uniform bound for the projected rank -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem threeCharts : ThreeCharts := threeCharts_of_basis chartOn

theorem wideThree : WideThree := wideThree_of_basis chartOn

theorem votes : Votes := votes_of_pins exchangeSection

theorem compareReleases : CompareReleases := compareReleases_of_votes votes

theorem fewExceptional : FewExceptional := fewExceptional_of_compare countPatterns compareReleases

theorem markRankBound : MarkRankBound := markRankBound_of_count fewExceptional clearPins

theorem markRank_mono : Monotone markRank := by
  intro a b h
  unfold markRank
  gcongr

end GroupOptimization.GeneralDeltaIP.PairRepair
