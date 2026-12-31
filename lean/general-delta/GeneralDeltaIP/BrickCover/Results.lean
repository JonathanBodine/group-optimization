import GeneralDeltaChallenges.BrickWall
import GeneralDeltaIP.TrackWall.Results
import GeneralDeltaIP.BrickUnique.Results

/-! # Every link of the trimmed wall belongs to a brick -/

namespace GroupOptimization.GeneralDeltaIP.Brick

open Tracks Wall

variable {r : ℕ}

private theorem horizontal_side {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    ∃ i : Fin 6, dx (start i) = a ∧ dy (start i) = b ∧
      dx (finish i) = a+1 ∧ dy (finish i) = b := by
  interval_cases a <;> interval_cases b <;> decide

private theorem vertical_side {a : ℕ} (ha : a = 0 ∨ a = 2) :
    ∃ i : Fin 6, dx (start i) = a ∧ dy (start i) = 0 ∧
      dx (finish i) = a ∧ dy (finish i) = 1 := by
  rcases ha with rfl | rfl <;> decide

/- On the top row only the preceding strip is available. In an interior
row the two strips have opposite parity, so one covers each end. -/
private theorem strip {p q : ℕ} (left : Point r p q) (right : Point r (p+1) q) :
    ∃ u : ℕ, u < r-1 ∧ u+1 ≤ q ∧ q ≤ u+2 ∧ 2 ≤ p + u%2 ∧ p + u%2 < 2*r := by
  unfold Point at left right
  by_cases h : q < r ∧ 2 ≤ p + (q-1)%2 ∧ p + (q-1)%2 < 2*r
  · exact ⟨q-1,by omega⟩
  refine ⟨q-2,?_⟩
  split_ifs at left right <;> omega

private theorem horizontal {p q : ℕ} (left : Point r p q) (right : Point r (p+1) q) :
    ∃ j : Tile r, x j ≤ p ∧ p ≤ x j+1 ∧ y j ≤ q ∧ q ≤ y j+1 := by
  obtain ⟨u,hu,hq,hq',hp,hp'⟩ := strip left right
  let d := (p + u%2 - 2)/2
  have bound : d < r-1 := by unfold d; omega
  refine ⟨(⟨u,hu⟩,⟨d,bound⟩),?_⟩
  dsimp only [x,y,d]
  omega

private theorem vertical {p q : ℕ} (hr : 2 ≤ r) (low : Point r p q)
    (high : Point r p (q+1)) (odd : (p+q)%2 = 1) :
    ∃ j : Tile r, (p = x j ∨ p = x j+2) ∧ q = y j := by
  unfold Point at low high
  let u := q-1
  have hu : u < r-1 := by unfold u; omega
  let d := min ((p + u%2 - 2)/2) (r-2)
  have bound : d < r-1 := by unfold d; omega
  refine ⟨(⟨u,hu⟩,⟨d,bound⟩),?_⟩
  dsimp only [x,y,d,u]
  omega

theorem cover : Cover := by
  intro r hr v e placed drawn l
  let P := lo r l
  let Q := hi r l
  have hit (j : Tile r) (i : Fin 6)
      (a : col P = x j + dx (start i)) (b : row P = y j + dy (start i))
      (c : col Q = x j + dx (finish i)) (d : row Q = y j + dy (finish i)) :
      l ∈ Set.range (e j) := by
    refine ⟨i,unique r _ _ ?_ ?_⟩
    · rw [(drawn j i).1]
      exact (wallPoints r).2.2 _ P ((placed _ _).1.trans a.symm) ((placed _ _).2.trans b.symm)
    rw [(drawn j i).2]
    exact (wallPoints r).2.2 _ Q ((placed _ _).1.trans c.symm) ((placed _ _).2.trans d.symm)
  have low := (wallPoints r).1 P
  have high := (wallPoints r).1 Q
  rcases (wallSteps r P Q).mp ⟨l,rfl,rfl⟩ with ⟨a,b⟩ | ⟨a,b,odd⟩
  · rw [← a,← b] at high
    obtain ⟨j,px,xp,py,yp⟩ := horizontal low high
    obtain ⟨i,ax,ay,bx,by'⟩ := horizontal_side (a := col P - x j) (b := row P - y j)
      (by omega) (by omega)
    exact ⟨j,hit j i (by omega) (by omega) (by omega) (by omega)⟩
  rw [← a,← b] at high
  obtain ⟨j,px,py⟩ := vertical hr low high odd
  obtain ⟨i,ax,ay,bx,by'⟩ := vertical_side (a := col P - x j) (by omega)
  exact ⟨j,hit j i (by omega) (by omega) (by omega) (by omega)⟩

end GroupOptimization.GeneralDeltaIP.Brick
