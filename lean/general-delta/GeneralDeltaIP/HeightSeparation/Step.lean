import GeneralDeltaChallenges.HeightSeparation

/-!
# A perturbation along one vertex

Increase weights on cuts containing the chosen vertex and decrease the
others proportionally, or reverse both signs. For a pair starting at
that vertex all separating cuts move the height difference in the same
direction. On any other pair the change costs at most the same fraction
of its own distance.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Separation

open Finset

variable {V I : Type} [DecidableEq V] [Fintype I] (S : I → Finset V) (w : I → ℝ)

def direction (x : V) (i : I) : ℝ := if x ∈ S i then w i else -w i

theorem aligned (x y : V) :
    cutHeight S (direction S w x) x - cutHeight S (direction S w x) y = cutDistance S w x y := by
  unfold cutHeight cutDistance
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x ∈ S i <;> by_cases hy : y ∈ S i <;> simp [direction, hx, hy]

theorem bounded (hw : ∀ i, 0 ≤ w i) (x a b : V) :
    |cutHeight S (direction S w x) a - cutHeight S (direction S w x) b| ≤ cutDistance S w a b := by
  unfold cutHeight cutDistance
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have unit : |direction S w x i| = w i := by
    unfold direction
    split <;> simp [abs_of_nonneg (hw i)]
  by_cases ha : a ∈ S i <;> by_cases hb : b ∈ S i <;> simp [ha, hb, unit]

theorem gap_add (u d : I → ℝ) (c : ℝ) (a b : V) :
    cutHeight S (u + c • d) a - cutHeight S (u + c • d) b =
      (cutHeight S u a - cutHeight S u b) + c * (cutHeight S d a - cutHeight S d b) := by
  have lin (x : V) : cutHeight S (u + c • d) x = cutHeight S u x + c * cutHeight S d x := by
    unfold cutHeight
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hx : x ∈ S i <;> simp [hx]
  rw [lin, lin, mul_sub, add_sub_add_comm]

/-- Choose the direction that reinforces the current difference. -/
theorem reinforce (g d : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ c : ℝ, |c| = ε ∧ ε * d ≤ |g + c * d| := by
  rcases le_total 0 g with h | h
  · exact ⟨ε, abs_of_pos pos, (le_add_of_nonneg_left h).trans (le_abs_self _)⟩
  · refine ⟨-ε, by rw [abs_neg, abs_of_pos pos], ?_⟩
    exact le_trans (by linarith : ε * d ≤ -(g + -ε * d)) (neg_le_abs _)

end GroupOptimization.GeneralDeltaIP.Packing.Separation
