import GeneralDeltaChallenges.WallGraphBars
import GeneralDeltaIP.WallGraphRect.Results

/-! # Straight bars separating two interior sites -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks Wall

variable {h x y w : ℕ} {v z : Site h}

private theorem vertical_bar (sq : Square h x y w) (mv : middle x y w v)
    (mz : middle x y w z) (c : ℕ)
    (sep : (col v < c ∧ c+1 < col z) ∨ (col z < c ∧ c+1 < col v)) :
    AcrossV x y w v z := by
  obtain ⟨left,top,right,bottom,wide⟩ := sq
  unfold middle at mv mz
  refine ⟨rect h c (c+1) y (y+w),rect h x (c-1) (y+4) (y+w-4),
    rect h (c+2) (x+w) (y+4) (y+w-4),?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · apply Set.disjoint_left.mpr
    intro u hu hu'
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq,Set.mem_union] at hu hu'
    omega
  · apply rectConnected <;> omega
  · intro u hu
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq] at hu
    unfold sideV
    omega
  · obtain ⟨u,cu,ru⟩ := atSite h c y (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,⟨by omega,by omega,by omega,by omega⟩,ru⟩
  · obtain ⟨u,cu,ru⟩ := atSite h c (y+w) (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,⟨by omega,by omega,by omega,by omega⟩,ru⟩
  · apply rectConnected <;> omega
  · apply rectConnected <;> omega
  · intro u hu
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq,Set.mem_union] at hu
    unfold sideH
    omega
  · obtain ⟨u,cu,ru⟩ := atSite h x (y+4) (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,.inl ⟨by omega,by omega,by omega,by omega⟩,cu⟩
  · obtain ⟨u,cu,ru⟩ := atSite h (x+w) (y+4) (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,.inr ⟨by omega,by omega,by omega,by omega⟩,cu⟩
  simp only [rect,Perimeter.box,Set.mem_ofPred_eq]
  omega

private theorem horizontal_bar (sq : Square h x y w) (mv : middle x y w v)
    (mz : middle x y w z) (c : ℕ)
    (sep : (row v < c ∧ c < row z) ∨ (row z < c ∧ c < row v)) :
    AcrossH x y w v z := by
  obtain ⟨left,top,right,bottom,wide⟩ := sq
  unfold middle at mv mz
  refine ⟨rect h x (x+w) c c,rect h (x+4) (x+w-4) y (c-1),
    rect h (x+4) (x+w-4) (c+1) (y+w),?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · apply Set.disjoint_left.mpr
    intro u hu hu'
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq,Set.mem_union] at hu hu'
    omega
  · apply rectConnected <;> omega
  · intro u hu
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq] at hu
    unfold sideH
    omega
  · obtain ⟨u,cu,ru⟩ := atSite h x c (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,⟨by omega,by omega,by omega,by omega⟩,cu⟩
  · obtain ⟨u,cu,ru⟩ := atSite h (x+w) c (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,⟨by omega,by omega,by omega,by omega⟩,cu⟩
  · apply rectConnected <;> omega
  · apply rectConnected <;> omega
  · intro u hu
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq,Set.mem_union] at hu
    unfold sideV
    omega
  · obtain ⟨u,cu,ru⟩ := atSite h (x+4) y (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,.inl ⟨by omega,by omega,by omega,by omega⟩,ru⟩
  · obtain ⟨u,cu,ru⟩ := atSite h (x+4) (y+w) (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,.inr ⟨by omega,by omega,by omega,by omega⟩,ru⟩
  simp only [rect,Perimeter.box,Set.mem_ofPred_eq]
  omega

theorem straight : Straight := by
  intro h x y w i j g d fit v z hv hz outside
  obtain ⟨sq,smallX,smallY,bigX,bigY,_,high,_⟩ := fit
  simp only [centerBox,rect,Perimeter.box,Set.mem_ofPred_eq] at hv
  have mv : middle x y w v := by unfold middle; omega
  rcases outside with left | right | top | bottom
  · exact .inr (vertical_bar sq mv hz (i+1) (by omega))
  · exact .inr (vertical_bar sq mv hz (i+2*g-1) (by omega))
  · exact .inl (horizontal_bar sq mv hz (j+1) (by omega))
  exact .inl (horizontal_bar sq mv hz (j+g) (by omega))

end GroupOptimization.GeneralDeltaIP.WallGraph
