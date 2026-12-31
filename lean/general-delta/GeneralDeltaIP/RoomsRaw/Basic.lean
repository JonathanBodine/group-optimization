import GeneralDeltaChallenges.RoomsRaw

/-! # Expanding the wall cells and locating their rim contacts -/

namespace GroupOptimization.GeneralDeltaIP.Rooms

open WallGraph Wall Tracks

private theorem owner_rim {h : ℕ} {d : Link h → ℕ} {v : Mark d} (hit : v ∈ rim d) :
    rimSite (owner d v) := by
  cases v with
  | inl s => exact hit
  | inr i =>
    change rimLink i.1 at hit
    change rimSite (lo h i.1)
    rcases hit with ⟨_,top | bottom⟩ | ⟨left,_⟩ | ⟨right,_⟩
    · exact .inl top
    · exact .inr (.inl bottom)
    · exact .inr (.inr (.inl left))
    exact .inr (.inr (.inr right))

theorem raw_of : Cells → Expand → Raw := by
  intro cells expand E V a b H h W large odd
  obtain ⟨layout,corners,interior⟩ := cells h large odd
  obtain ⟨tied,touch⟩ := expand W
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i j hi hj
    obtain ⟨s,hs⟩ := layout.live i j hi hj
    exact ⟨_,.inl s,hs,rfl⟩
  · exact fun i j hi hj ↦ tied _ (layout.tied i j hi hj)
  · rintro i j s t hi hj hs ht _ ⟨v,hv,rfl⟩ ⟨w,hw,eq⟩
    obtain rfl := W.vertices eq
    exact layout.apart i j s t hi hj hs ht (owner W.d w) hv hw
  · exact fun i j hi hj ↦ touch _ _ (layout.across i j hi hj)
  · exact fun i j hi hj ↦ touch _ _ (layout.along i j hi hj)
  · rintro _ ⟨_,_,_,_,_,_,v,_,rfl⟩
    exact Set.mem_range_self v
  · rintro i _ ⟨s,hs,rfl⟩
    exact ⟨.inl s,corners i s hs,rfl⟩
  intro i j ip ih jp jh
  apply Set.disjoint_left.mpr
  rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,eq⟩
  obtain rfl := W.vertices eq
  exact interior i j ip ih jp jh (owner W.d w) hv (owner_rim hw)

end GroupOptimization.GeneralDeltaIP.Rooms
