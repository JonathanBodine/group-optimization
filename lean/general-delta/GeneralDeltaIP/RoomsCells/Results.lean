import GeneralDeltaChallenges.RoomsRaw
import GeneralDeltaIP.TrackWall.Results

/-! # A rectangular layout from consecutive column pairs of the wall -/

namespace GroupOptimization.GeneralDeltaIP.Rooms

open Wall Tracks WallGraph

private theorem pointIn {h i j x : ℕ} (odd : h%2 = 1)
    (left : 2*i+1 ≤ x) (right : x ≤ 2*i+2)
    (low : j+1 ≤ h) (endX : x ≤ 2*h)
    (top : j = 0 → x ≠ 1) (bottom : j+1 = h → x ≠ 2*h) :
    ∃ s ∈ cell h i j, col s = x ∧ row s = j+1 := by
  have live : Point h x (j+1) := by
    unfold Point
    rw [odd]
    split <;> omega
  obtain ⟨s,hx,hy⟩ := (wallPoints h).2.1 x (j+1) live
  exact ⟨s,⟨hx.symm ▸ left,hx.symm ▸ right,hy⟩,hx,hy⟩

theorem cells : Cells := by
  intro h size odd
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i j hi hj
    let x := if i = 0 then 2 else 2*i+1
    obtain ⟨s,hs,_⟩ := pointIn (i := i) (j := j) (x := x) odd
      (by unfold x; split <;> omega) (by unfold x; split <;> omega) (by omega)
      (by unfold x; split <;> omega) (by unfold x; split <;> omega) (by unfold x; split <;> omega)
    exact ⟨s,hs⟩
  · rintro i j _ _ w flat s ⟨l,r,y⟩ t ⟨l',r',y'⟩
    apply wallLine h s t (cell h i j) w (y.trans y'.symm)
    · intro u yu lo hi
      exact ⟨by omega,by omega,yu.trans y⟩
    exact fun e a b ↦ flat _ a _ b ⟨e,trivial,Or.inl ⟨rfl,rfl⟩⟩
  · rintro i j u v _ _ _ _ s ⟨l,r,y⟩ ⟨l',r',y'⟩
    omega
  · intro i j hi hj
    obtain ⟨s,hs,xs,ys⟩ := pointIn (i := i) (j := j) (x := 2*i+2) odd
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨t,ht,xt,yt⟩ := pointIn (i := i+1) (j := j) (x := 2*i+3) odd
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨e,l,r⟩ := (wallSteps h s t).mpr (Or.inl ⟨by omega,ys.trans yt.symm⟩)
    exact ⟨s,hs,t,ht,e,trivial,Or.inl ⟨l,r⟩⟩
  · intro i j hi hj
    let x := 2*i+2-j%2
    obtain ⟨s,hs,xs,ys⟩ := pointIn (i := i) (j := j) (x := x) odd
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨t,ht,xt,yt⟩ := pointIn (i := i) (j := j+1) (x := x) odd
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨e,l,r⟩ := (wallSteps h s t).mpr (Or.inr ⟨xs.trans xt.symm,by omega,by omega⟩)
    exact ⟨s,hs,t,ht,e,trivial,Or.inl ⟨l,r⟩⟩
  · intro i s corner
    fin_cases i <;> simp [WallGraph.corner,cell,cX,cY] at corner ⊢ <;> omega
  rintro i j _ _ _ _ s ⟨l,r,y⟩
  unfold rimSite
  omega

end GroupOptimization.GeneralDeltaIP.Rooms
