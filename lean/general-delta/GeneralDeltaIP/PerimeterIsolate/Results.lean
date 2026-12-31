import GeneralDeltaChallenges.PerimeterPlace
import GeneralDeltaIP.PerimeterOrder.Results
import GeneralDeltaIP.TrackWall.Results

/-! # Side coordinates and isolation of scheduled marks -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Wall Tracks

theorem coordinates {r : ℕ} (e : Side) (P Q : Site r) :
    depth e P = depth e Q → along e P = along e Q → P = Q := by
  intro d t
  have p := (wallPoints r).1 P
  have q := (wallPoints r).1 Q
  unfold Point at p q
  unfold depth size insideOf at d
  unfold along at t
  apply (wallPoints r).2.2 P Q <;> split_ifs at d t <;> omega

private theorem positive {r : ℕ} (e : Side) (P : Site r) : 1 ≤ depth e P := by
  have p := (wallPoints r).1 P
  unfold Point at p
  unfold depth size insideOf
  split_ifs <;> omega

theorem atWall : AtWall := by
  rintro r A e D (P | ⟨j,k⟩) _ _ bound
  · exact ⟨rfl,positive e P,bound⟩
  refine ⟨rfl,positive e (lo r j),bound,?_⟩
  have p := (wallPoints r).1 (lo r j)
  have q := (wallPoints r).1 (hi r j)
  have step := (wallSteps r (lo r j) (hi r j)).mp ⟨j,rfl,rfl⟩
  unfold Point at p q
  simp only [owner, Sum.elim_inr, depth, size, insideOf, along]
  split_ifs <;> omega

private theorem touched {r : ℕ} {D : Link r → ℕ} {j : Link r} {x : Mark D}
    (e : Side) (t : Touch (lo r) (hi r) D j x) :
    along e (lo r j) ≤ along e (owner D x) ∧
    along e (owner D x) ≤ along e (lo r j) + 1 := by
  have step := (wallSteps r (lo r j) (hi r j)).mp ⟨j,rfl,rfl⟩
  rcases t with rfl | rfl | ⟨k,rfl⟩
  · exact ⟨le_rfl,Nat.le_succ _⟩
  · simp only [owner,Sum.elim_inl,id_eq,along]
    split_ifs <;> omega
  exact ⟨le_rfl,Nat.le_succ _⟩

theorem isolate : Isolate := by
  intro J r e D x schedule
  constructor
  · intro j eq
    have step := (wallSteps r (hi r j) (hi r j)).mp ⟨j,eq,rfl⟩
    omega
  intro j i k ti tk
  by_contra ne
  have gap := wellSeparated _ _ schedule i k ne
  simp only [Gap,Function.comp_apply] at gap
  have left := touched e ti
  have right := touched e tk
  omega

end GroupOptimization.GeneralDeltaIP.Perimeter
