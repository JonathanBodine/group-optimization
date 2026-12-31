import GeneralDeltaChallenges.OrientedCoordinates

/-! # Active cuts and compatible orientations -/

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Roles

theorem activeAt : Active := by
  intro h k F d i j c x y same low high
  cases d <;> simp [pos, cut, sign] at low high
  · refine ⟨⟨(site F i,x),rfl,?_⟩, ⟨(site F j,y),same.symm,?_⟩⟩ <;> omega
  · refine ⟨⟨(site F j,y),same.symm,?_⟩, ⟨(site F i,x),rfl,?_⟩⟩ <;> omega

theorem compatible : Compatible := by
  intro h k F a b d
  rcases F.layout.agree a b with same | opposite
  · refine ⟨d, ?_⟩
    intro c t ac at' bc bt lt
    have forward := same (link F c) ⟨ac,bc⟩ (link F t) ⟨at',bt⟩
    have reverse := same (link F t) ⟨at',bt⟩ (link F c) ⟨ac,bc⟩
    cases d <;> simp [cut, sign] at lt ⊢ <;> omega
  · refine ⟨!d, ?_⟩
    intro c t ac at' bc bt lt
    have forward := opposite (link F c) ⟨ac,bc⟩ (link F t) ⟨at',bt⟩
    have reverse := opposite (link F t) ⟨at',bt⟩ (link F c) ⟨ac,bc⟩
    cases d <;> simp [cut, sign] at lt ⊢ <;> omega

end GroupOptimization.GeneralDeltaIP.Oriented
