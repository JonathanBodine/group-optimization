import GeneralDeltaChallenges.TrackWall
import GeneralDeltaIP.TrackBand.Results

/-! # Horizontal intervals and vertical contacts in a banded wall -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Wall BoxGrid

private theorem middle {r x y : ℕ} (left : 2 ≤ x) (right : x < 2*r)
    (bot : 1 ≤ y) (top : y ≤ r) : Point r x y := by
  unfold Point
  split <;> omega

/-- Between two interior witnesses for consecutive values there is an adjacent pair. -/
private theorem transition {g : ℕ → ℕ} (mono : Monotone g) {a b i : ℕ}
    (ha : g a = i) (hb : g b = i+1) :
    ∃ x, a ≤ x ∧ x+1 ≤ b ∧ g x = i ∧ g (x+1) = i+1 := by
  have hit : ∃ x, i+1 ≤ g x := ⟨b,hb.ge⟩
  let y := Nat.find hit
  have up : i+1 ≤ g y := Nat.find_spec hit
  have large : a < y := by
    by_contra! le
    have := mono le
    omega
  have small : y ≤ b := Nat.find_min' hit hb.ge
  have prev : ¬ i+1 ≤ g (y-1) := Nat.find_min hit (show y-1 < y by omega)
  have lo := mono (show a ≤ y-1 by omega)
  have hi := mono small
  refine ⟨y-1,by omega,by omega,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  omega

theorem wallMesh_of_parts (points : WallPoints) (steps : WallSteps) (line : WallLine) :
    WallMesh := by
  intro r m b f tall wide slope
  obtain ⟨valid,site,_⟩ := points r
  obtain ⟨mono,square⟩ := bandShape b m f slope
  let X : Site r → ℕ := fun P ↦ band m b f (col P) (row P)
  let Y : Site r → ℕ := fun P ↦ row P - 1
  have member {i j x : ℕ} {P : Site r} (hx : col P = x) (hy : row P = j+1)
      (value : band m b f x (j+1) = i) : P ∈ cell X Y i j := by
    exact ⟨by simp only [X,hx,hy,value],by simp [Y,hy]⟩
  change Mesh (lo r) (hi r) m (r-1) X Y
  constructor
  · intro P
    exact ⟨min_le_left _ _,Nat.sub_le_sub_right (valid P).2.2.2.1 1⟩
  · intro i hi j hj
    obtain ⟨x,l,h,ok⟩ := square i hi (j+1)
    obtain ⟨P,hx,hy⟩ := site x (j+1) (middle l (by omega) (by omega) (by omega))
    exact ⟨P,member hx hy (ok x _ le_rfl (by omega) le_rfl (by omega))⟩
  · intro i _ j _ w flat P hP Q hQ
    have side (T : Site r) (mem : T ∈ cell X Y i j) : row T = j+1 := by
      have := (valid T).2.2.1
      have eq : row T - 1 = j := mem.2
      omega
    have eq := (side P hP).trans (side Q hQ).symm
    refine line r P Q _ w eq ?_ flat
    intro T rowT low high
    refine ⟨?_,by simp only [Y,rowT,side P hP,Nat.add_sub_cancel]⟩
    have left : band m b f (col P) (row P) = i := hP.1
    have right : band m b f (col Q) (row P) = i := by rw [eq]; exact hQ.1
    unfold X
    rw [rowT]
    rcases le_total (col P) (col Q) with le|le
    · rw [min_eq_left le] at low
      rw [max_eq_right le] at high
      exact le_antisymm ((mono _ high).trans_eq right) (left.symm.trans_le (mono _ low))
    rw [min_eq_right le] at low
    rw [max_eq_left le] at high
    exact le_antisymm ((mono _ high).trans_eq left) (right.symm.trans_le (mono _ low))
  · intro i hi j hj
    obtain ⟨a,ha,_,left⟩ := square i hi.le (j+1)
    obtain ⟨b',_,hb,right⟩ := square (i+1) hi (j+1)
    obtain ⟨x,hx,hy,h,k⟩ := transition (mono (j+1))
      (left a _ le_rfl (by omega) le_rfl (by omega))
      (right b' _ le_rfl (by omega) le_rfl (by omega))
    obtain ⟨P,px,py⟩ := site x (j+1) (middle (by omega) (by omega) (by omega) (by omega))
    obtain ⟨Q,qx,qy⟩ := site (x+1) (j+1) (middle (by omega) (by omega) (by omega) (by omega))
    obtain ⟨e,rfl,rfl⟩ := (steps r P Q).mpr (.inl ⟨by rw [px,qx],py.trans qy.symm⟩)
    exact ⟨e,.inl ⟨member px py h,member qx qy k⟩⟩
  intro i hi j hj
  obtain ⟨x,l,h,ok⟩ := square i hi (j+1)
  have pick : ∃ a, x ≤ a ∧ a ≤ x+1 ∧ (a+(j+1))%2 = 1 := by
    by_cases odd : (x+(j+1))%2 = 1
    · exact ⟨x,le_rfl,by omega,odd⟩
    exact ⟨x+1,by omega,le_rfl,by omega⟩
  obtain ⟨a,low,high,odd⟩ := pick
  obtain ⟨P,px,py⟩ := site a (j+1) (middle (by omega) (by omega) (by omega) (by omega))
  obtain ⟨Q,qx,qy⟩ := site a (j+1+1) (middle (by omega) (by omega) (by omega) (by omega))
  obtain ⟨e,rfl,rfl⟩ := (steps r P Q).mpr
    (.inr ⟨px.trans qx.symm,by rw [py,qy],by rw [px,py,odd]⟩)
  exact ⟨e,.inl ⟨member px py (ok a _ low high le_rfl (by omega)),
    member qx qy (ok a _ low high (by omega) le_rfl)⟩⟩

end GroupOptimization.GeneralDeltaIP.Tracks
