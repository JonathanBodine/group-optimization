import GeneralDeltaChallenges.LiftBox

/-! # Testing a linear objective on mixtures of cube corners -/

namespace GroupOptimization.GeneralDeltaIP.Gain.ResidualDual

open Matrix Finset

variable {N h : ℕ}

def corner (b : Fin N → Bool) (i : Fin N) : ℤ := if b i then 1 else -1

private theorem mean_row (w : (Fin N → Bool) → ℝ) (c : Fin N → ℤ) :
    realGain c ⬝ᵥ (∑ b, w b • realGain (corner b)) =
      ∑ b, w b * ((c ⬝ᵥ corner b : ℤ) : ℝ) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, realGain, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

private theorem mean_box (w : (Fin N → Bool) → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hs : ∑ b, w b = 1) (i : Fin N) :
    |(∑ b, w b • realGain (corner b)) i| ≤ 1 := by
  rw [Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) hs
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hw b), realGain, corner]
  split <;> simp

/-- The negative of a centered mixture is a feasible kernel point.
Its upper bound yields the lower bound required by dual pricing. -/
theorem mixture {T : Matrix (Fin h) (Fin N) ℤ} (c : Fin N → ℤ) (K : ℕ)
    (small : ∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) → realMatrix T *ᵥ x = 0 →
      realGain c ⬝ᵥ x ≤ (K : ℝ))
    (w : (Fin N → Bool) → ℝ) (hw : ∀ b, 0 ≤ w b) (hs : ∑ b, w b = 1)
    (ht : ∀ j, ∑ b, w b * ((T *ᵥ corner b) j : ℝ) = ((0 : Fin h → ℤ) j : ℝ)) :
    ((-(K : ℤ) : ℤ) : ℝ) ≤ ∑ b, w b * ((c ⬝ᵥ corner b : ℤ) : ℝ) := by
  let x := ∑ b, w b • realGain (corner b)
  have hx : realMatrix T *ᵥ x = 0 := by
    funext j
    change realGain (T j) ⬝ᵥ x = 0
    unfold x
    rw [mean_row]
    simpa only [Pi.zero_apply, Int.cast_zero, Matrix.mulVec] using ht j
  have h := small (-x) (fun i ↦ by rw [Pi.neg_apply, abs_neg]; exact mean_box w hw hs i)
    (by rw [mulVec_neg, hx, neg_zero])
  unfold x at h
  rw [dotProduct_neg, mean_row] at h
  rw [Int.cast_neg, Int.cast_natCast]
  exact neg_le.mp h

end GroupOptimization.GeneralDeltaIP.Gain.ResidualDual
