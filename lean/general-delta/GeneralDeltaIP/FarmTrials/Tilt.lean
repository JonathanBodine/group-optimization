import GeneralDeltaChallenges.FarmTrials
import GeneralDeltaChallenges.FarmLP
import GeneralDeltaIP.GridDigits.Results

/-! # Lexicographic tilt on a bounded box of doubled heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm.Trials

open Finset Matrix Stable

variable {n s : ℕ} {F : Farm n s} {k : ℕ} {x y : Fin n → ℤ}

def digits (n k : ℕ) := Box.tilt k (0 : Fin n → ℤ)

def noise (n k : ℕ) := (∑ i, digits n k i) * (2 * (k:ℤ))

def scale (n k : ℕ) := 2 * noise n k + 1

private theorem nonneg (n k : ℕ) (i : Fin n) : 0 ≤ digits n k i := by
  simp [digits,Box.tilt,Box.base]
  positivity

theorem scale_pos (n k : ℕ) : 0 < scale n k := by
  have h : 0 ≤ noise n k :=
    mul_nonneg (sum_nonneg fun i _ ↦ nonneg n k i) (by positivity)
  unfold scale
  omega

private theorem noise_bound (h : Box.restricts k x) : |digits n k ⬝ᵥ x| ≤ noise n k := by
  rw [noise,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg (nonneg n k i)]
  exact mul_le_mul_of_nonneg_left (h i) (nonneg n k i)

theorem improve (hx : Box.restricts k x) (hy : Box.restricts k y) (lt : F.score x < F.score y) :
    F.tilted (digits n k) (scale n k) x < F.tilted (digits n k) (scale n k) y := by
  have h := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt lt) (scale_pos n k).le
  rw [mul_add,mul_one] at h
  have gap : digits n k ⬝ᵥ x < scale n k + digits n k ⬝ᵥ y := by
    have a := abs_le.mp (noise_bound hx)
    have b := abs_le.mp (noise_bound hy)
    unfold scale
    omega
  unfold tilted
  rw [dotProduct,dotProduct] at gap
  omega

theorem unique (hx : Box.restricts k x) (hy : Box.restricts k y)
    (e : F.tilted (digits n k) (scale n k) x = F.tilted (digits n k) (scale n k) y) : x = y := by
  have eq := le_antisymm (le_of_not_gt fun lt ↦ e.symm.not_lt (improve hy hx lt))
    (le_of_not_gt fun lt ↦ e.not_lt (improve hx hy lt))
  apply (Box.gridDigits k 0).1 x y hx hy
  unfold tilted at e
  rw [eq] at e
  exact add_left_cancel e

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm.Trials
