import GeneralDeltaChallenges.TrackMarks
import GeneralDeltaIP.TrackWall.Results

/-! # Clearance for the movable wall slots -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Wall

private theorem touchedEnd {r : ℕ} {D : Link r → ℕ} {e : Link r} {x : Mark D}
    (t : Touch (lo r) (hi r) D e x) :
    owner D x = lo r e ∨ owner D x = hi r e := by
  rcases t with rfl | rfl | ⟨j,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem isolatedOfClear {R : Type} {r s : ℕ} {D : Link r → ℕ} {x : R → Mark D}
    (pos : 1 ≤ s) (c : Clear D x s) : Isolated (lo r) (hi r) D x := by
  constructor
  · intro e eq
    have step := (wallSteps r (hi r e) (hi r e)).mp ⟨e,eq,rfl⟩
    omega
  intro e i j a b
  apply c.2 i j
  have step := (wallSteps r (lo r e) (hi r e)).mp ⟨e,rfl,rfl⟩
  simp only [Function.comp_apply,within,close]
  rcases touchedEnd a with l|l <;> rcases touchedEnd b with m|m <;> rw [l,m] <;> omega

theorem enough : Enough := by
  intro R r h D x size c
  unfold margin at size
  refine ⟨isolatedOfClear (by unfold margin; omega) c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · unfold width
    omega
  · unfold width
    omega
  · unfold count
    omega
  · unfold count
    omega
  · intro i j near
    apply c.2 i j
    simp only [Function.comp_apply, leftSlot, height, within, close, margin] at near ⊢
    omega
  intro i
  have bounds := c.1 i
  unfold inside margin at bounds
  simp only [leftSlot,height,width,count]
  omega

end GroupOptimization.GeneralDeltaIP.Tracks
