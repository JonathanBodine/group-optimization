import GeneralDeltaIP.ResidualDual.Corners
import GeneralDeltaIP.DualPrice.Basic

/-! # A rational row approximation from bounded kernel support

Price the corners of the cube with their T-images as gains. Testing the
dual inequalities on the signs of the residual gives its ℓ¹ bound.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix ResidualDual

variable {N h : ℕ}

private theorem residual_corner (v : Fin N → ℚ) :
    ∃ b : Fin N → Bool, v ⬝ᵥ (fun i ↦ (corner b i : ℚ)) = ∑ i, |v i| := by
  refine ⟨fun i ↦ decide (0 ≤ v i), Finset.sum_congr rfl fun i _ ↦ ?_⟩
  by_cases hi : 0 ≤ v i
  · simp [corner, hi, abs_of_nonneg hi]
  · simp [corner, hi, abs_of_neg (lt_of_not_ge hi)]

theorem residual_dual {T : Matrix (Fin h) (Fin N) ℤ} (c : Fin N → ℤ) (K : ℕ)
    (small : ∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) → realMatrix T *ᵥ x = 0 →
      realGain c ⬝ᵥ x ≤ (K : ℝ)) :
    ∃ p : Fin h → ℚ, (∑ i, |(c i : ℚ) - (p ᵥ* overQ T) i|) ≤ (K : ℚ) := by
  obtain ⟨p, hp⟩ := DualPrice.exists_price (v := fun b ↦ T *ᵥ corner b)
    (c := fun b ↦ c ⬝ᵥ corner b) (t := 0) (V := -(K : ℤ)) (mixture c K small)
  let q := fun i ↦ (c i : ℚ)
  obtain ⟨b, hb⟩ := residual_corner (p ᵥ* overQ T - q)
  let u := fun i ↦ (corner b i : ℚ)
  have ht : overQ T *ᵥ u = fun j ↦ ((T *ᵥ corner b) j : ℚ) :=
    funext fun j ↦ ((Int.castRingHom ℚ).map_mulVec T (corner b) j).symm
  have hc : q ⬝ᵥ u = ((c ⬝ᵥ corner b : ℤ) : ℚ) := by
    simp [q, u, dotProduct]
  have bound : -(K : ℚ) + p ⬝ᵥ (overQ T *ᵥ u) ≤ q ⬝ᵥ u := by
    rw [ht, hc]
    simpa only [Pi.zero_apply, Int.cast_zero, sub_zero, Int.cast_neg,
      Int.cast_natCast, dotProduct] using hp b
  rw [dotProduct_mulVec] at bound
  refine ⟨p, ?_⟩
  calc
    _ = ∑ i, |(p ᵥ* overQ T - q) i| := Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
    _ = (p ᵥ* overQ T - q) ⬝ᵥ u := hb.symm
    _ ≤ (K : ℚ) := by rw [sub_dotProduct]; linarith

end GroupOptimization.GeneralDeltaIP.Gain
