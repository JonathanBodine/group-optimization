import GeneralDeltaChallenges.LiftGridGround
import GeneralDeltaIP.LiftGridBulk.Results
import GeneralDeltaIP.LiftGridSafe.Results
import GeneralDeltaIP.RectangleBelow.Results

/-! # A contact with the apex inside nested windows -/

namespace GroupOptimization.GeneralDeltaIP.LiftGrid

open Rectangle Rooms

theorem mark_of : Anchors → Safe → Mark := by
  intro anchors safe E V F _ G o L Z p c d q P n x y u v R A T B sheet first second bad
  have nestled : B ∪ T ⊆ A := by
    rw [Set.union_comm]
    apply below sheet.tab.layout first second
    obtain ⟨_,_,_,_,_,_⟩ := first.fits
    unfold beneath
    omega
  let S := bulk G.a G.b (Torso.ordinary G o) {o}ᶜ Z (B ∪ T)
  obtain ⟨low,_,tied⟩ := enlarge G.a G.b (Torso.ordinary G o) {o}ᶜ Z (B ∪ T)
    sheet.core.inside (nestled.trans first.sub) second.tied
  have avoid {D} (anchor : Anchor G o Z A R D) : Disjoint S D :=
    (safe first sheet.core.inside nestled anchor.low anchor.tied anchor.hit anchor.miss).symm
  obtain ⟨left,right,_⟩ := anchors sheet first
  refine ⟨S,low,tied,?_,avoid right,dirty bad ?_ low ?_⟩
  · have borderT := (anchors sheet second).2.2.2
    obtain ⟨_,z,_,_,eq,_⟩ := second.page
    have hz : z 0 ∈ T := eq ▸ Set.mem_range_self 0
    obtain ⟨i,j,xi,iu,yj,jv,h⟩ := (borderT hz).1
    obtain ⟨_,_,_,_,_,_⟩ := first.fits
    exact ⟨z 0,Or.inl (Or.inr hz),i,j,by omega,by omega,by omega,by omega,h⟩
  · rintro w (hw | ⟨D,reg,⟨r,hr,rb⟩,wd⟩)
    · exact Or.inl (Or.inl hw)
    exact Or.inr ⟨D,reg,⟨r,hr,Or.inl rb⟩,wd⟩
  apply Set.disjoint_left.mpr
  intro w hw rim
  exact Set.disjoint_left.mp (avoid left) hw
    ((sheet.rim.rim rim).resolve_left (fun eq ↦ low hw eq))

end GroupOptimization.GeneralDeltaIP.LiftGrid
