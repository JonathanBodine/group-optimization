import GeneralDeltaChallenges.WallRegionMode
import GeneralDeltaIP.WallRegionFit.Results

/-! # Choosing a rectangle that avoids the exceptional sites or meets them at scale -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open PortCut

theorem chooseScale : Choose := by
  intro r a b n s A fits enough
  by_cases avoid : ∃ i j, room r i j (Level s) ∧
      square r i j (Level s) ⊆ square r a b n ∧ Disjoint (square r i j (Level s)) A
  · obtain ⟨i,j,space,sub,dis⟩ := avoid
    obtain ⟨x,y,p,l,pl,mid,sites⟩ := fitting r i j (Level s) (s 0) space le_rfl
    exact ⟨0,Nat.zero_le _,x,y,p,l,⟨pl,mid.trans sub,sites.trans sub⟩,dis.mono_left mid⟩
  obtain ⟨x,y,p,l,fit⟩ := fitting r a b n (s (Level s)) fits ((le_max_right ..).trans enough)
  refine ⟨Level s,le_rfl,x,y,p,l,fit,?_⟩
  rw [Mode,ite_eq_right (show Level s ≠ 0 by unfold Level; omega)]
  intro i j space sub
  by_contra empty
  exact avoid ⟨i,j,space,sub.trans fit.2.1,Set.disjoint_left.mpr fun z hz ha ↦ empty ⟨z,hz,ha⟩⟩

end GroupOptimization.GeneralDeltaIP.WallRegion
