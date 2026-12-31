import GeneralDeltaIP.DualPrice.Normalize
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas

/-! # Rational dual prices for a real mixture bound

A rational Farkas certificate for infeasibility of the price inequalities
would give a real mixture violating the lower bound. Conversely, summing
the price inequalities against the mixture cancels the centered gains.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

namespace DualPrice

open Matrix

private theorem real_cast_sum {α : Type} [Fintype α] (f : α → ℚ) :
    ((∑ i, f i : ℚ) : ℝ) = ∑ i, (f i : ℝ) :=
  map_sum (Rat.castHom ℝ) f Finset.univ

variable {ι : Type} [Fintype ι] {r : ℕ} {v : ι → Fin r → ℤ} {c : ι → ℤ}
  {t : Fin r → ℤ} {V : ℤ}

theorem exists_price (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    (∀ j, ∑ i, w i * (v i j : ℝ) = (t j : ℝ)) → (V : ℝ) ≤ ∑ i, w i * (c i : ℝ)) :
    ∃ p : Fin r → ℚ, ∀ i, (V : ℚ) + ∑ j, p j * ((v i j : ℚ) - (t j : ℚ)) ≤ (c i : ℚ) := by
  let A : Matrix ι (Fin r) ℚ := Matrix.of fun i j => (v i j : ℚ) - t j
  let b := fun i => (c i : ℚ) - V
  suffices ∃ p, A *ᵥ p ≤ b by
    obtain ⟨p, hp⟩ := this
    refine ⟨p, fun i => ?_⟩
    rw [add_comm, ← le_sub_iff_add_le]
    simpa only [A, b, mulVec, dotProduct, of_apply, mul_comm] using hp i
  by_contra hn
  obtain ⟨y, hy, hg, hc⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp hn
  have hg' (j) : ∑ i, (y i : ℝ) * ((v i j : ℝ) - t j) = 0 := by
    have hj := congrFun hg j
    simp only [vecMul, dotProduct, A, of_apply, Pi.zero_apply] at hj
    simpa only [real_cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast, Rat.cast_zero]
      using congrArg (fun q : ℚ => (q : ℝ)) hj
  have hc' : ∑ i, (y i : ℝ) * ((c i : ℝ) - V) < 0 := by
    simp only [dotProduct, b] at hc
    simpa only [real_cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast, Rat.cast_zero]
      using (Rat.cast_lt (K := ℝ)).mpr hc
  obtain ⟨w, hw, hs, ht, hlt⟩ := normalize (fun i => Rat.cast_nonneg.mpr (hy i)) hg' hc'
  exact hlt.not_ge (h w hw hs ht)

theorem real_bound (hp : ∃ p : Fin r → ℚ, ∀ i,
    (V : ℚ) + ∑ j, p j * ((v i j : ℚ) - (t j : ℚ)) ≤ (c i : ℚ))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ht : ∀ j, ∑ i, w i * (v i j : ℝ) = (t j : ℝ)) :
    (V : ℝ) ≤ ∑ i, w i * (c i : ℝ) := by
  obtain ⟨p, hp⟩ := hp
  have h (i) : (V : ℝ) + ∑ j, (p j : ℝ) * ((v i j : ℝ) - (t j : ℝ)) ≤ (c i : ℝ) := by
    simpa only [real_cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_intCast]
      using (Rat.cast_le (K := ℝ)).mpr (hp i)
  have he (j) : ∑ i, w i * ((v i j : ℝ) - (t j : ℝ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ht, hs, one_mul, sub_self]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (hw i))
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
  rw [Finset.sum_comm]
  have hz (j) : ∑ i, w i * ((p j : ℝ) * ((v i j : ℝ) - (t j : ℝ))) = 0 := by
    simp_rw [mul_left_comm (w _) (p j : ℝ)]
    rw [← Finset.mul_sum, he, mul_zero]
  simp [hz]

end DualPrice

theorem dualPrice : DualPrice :=
  fun _ _ _ _ => ⟨DualPrice.exists_price, DualPrice.real_bound⟩

end GroupOptimization.GeneralDeltaIP.Gain
