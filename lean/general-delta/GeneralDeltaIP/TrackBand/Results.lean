import GeneralDeltaChallenges.TrackTents

/-! # A square of four adjacent positions in each band -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

theorem bandShape : BandShape := by
  intro b p f slope
  constructor
  · intro y
    apply monotone_nat_of_le_succ
    intro x
    have step := (slope.2 x y (x+1) y (by unfold within close; omega)).1
    simp only [band]
    omega
  intro i hi y
  -- At its first crossing the adjusted coordinate overshoots by at most one.
  have hit : ∃ x, 8*(i+b)+2 ≤ x + f x y := ⟨8*(i+b)+2,Nat.le_add_right _ _⟩
  let x := Nat.find hit
  have lo : 8*(i+b)+2 ≤ x + f x y := Nat.find_spec hit
  have bound : x ≤ 8*(i+b)+2 := Nat.find_min' hit (Nat.le_add_right _ _)
  have start : 2 ≤ x := by have := slope.1 x y; omega
  have before : ¬ 8*(i+b)+2 ≤ x-1 + f (x-1) y :=
    Nat.find_min hit (show x-1 < x by omega)
  have inc := (slope.2 x y (x-1) y (by unfold within close; omega)).1
  refine ⟨x,start,bound,?_⟩
  intro a c ha ha' hc hc'
  obtain ⟨left,right⟩ := slope.2 x y a c (by unfold within close; omega)
  unfold band
  omega

theorem bandGrid : BandGrid := by
  intro m n p b f wide slope
  obtain ⟨mono,square⟩ := bandShape b p f slope
  refine ⟨fun _ _ _ _ y _ h ↦ mono y h,fun _ _ _ _ ↦ min_le_left _ _,?_,?_⟩
  · intro i hi y _
    obtain ⟨x,_,bound,ok⟩ := square i hi y
    exact ⟨x,by omega,ok x y le_rfl (by omega) le_rfl (by omega)⟩
  intro i hi y _
  obtain ⟨x,_,bound,ok⟩ := square i hi y
  exact ⟨x,by omega,ok x y le_rfl (by omega) le_rfl (by omega),
    ok x (y+1) le_rfl (by omega) (by omega) le_rfl⟩

end GroupOptimization.GeneralDeltaIP.Tracks
