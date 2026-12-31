import GeneralDeltaIP.WordApprox.Bins

/-! # Approximating all multiplicities by divisible counts

Bin at precision finer than both ε/L and 1/L. After scaling, the error
is strictly below one. An integer that close to a point of [0,m] is
itself in [0,m], including when m is zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

private theorem count_bounds {m : ℕ} {y : ℝ} {z : ℤ}
    (hl : 0 ≤ y) (hu : y ≤ m) (he : |y - z| < 1) : 0 ≤ z ∧ z ≤ (m : ℤ) := by
  obtain ⟨lo,hi⟩ := abs_lt.mp he
  have h₁ : (-1 : ℤ) < z := by
    exact_mod_cast (show (-1 : ℝ) < z by linarith)
  have h₂ : z < (m : ℤ) + 1 := by
    exact_mod_cast (show (z : ℝ) < m + (1 : ℝ) by linarith)
  omega

/-- Uniform simultaneous rounding of counts at a proper multiple of L.
The threshold depends only on the type bound, the modulus and the error. -/
theorem approximate_counts (K L : ℕ) (hL : 0 < L) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ K →
      ∀ (m : ι → ℕ) (n : ℕ), B < n →
        ∃ (j : ℕ) (a : ι → ℕ), 0 < j ∧ j < n ∧ L ∣ j ∧
          ∀ i, a i ≤ m i ∧ L ∣ a i ∧ |(j : ℝ) / n * m i - a i| ≤ ε := by
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hd : 0 < min 1 ε := lt_min zero_lt_one hε
  obtain ⟨P,hP⟩ := exists_nat_gt ((L : ℝ) / min 1 ε)
  have hp : (0 : ℝ) < P := (div_pos hl hd).trans hP
  have pos : 0 < P := by exact_mod_cast hp
  have fine : (L : ℝ) * (1 / P) < min 1 ε := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ hd).mp hP
  refine ⟨L * P^K, Nat.mul_pos hL (pow_pos pos K),?_⟩
  intro ι _ hk m n hn
  obtain ⟨t,z,ht,hb,approx⟩ :=
    WordApprox.simultaneous hk pos (fun i ↦ (m i : ℝ) / n)
  have hj : L * t < n := (Nat.mul_le_mul_left L hb).trans_lt hn
  have upper : (↑(L * t) : ℝ) / n ≤ 1 := by
    have lt : (↑(L * t) : ℝ) < n := by exact_mod_cast hj
    exact div_le_one_of_le₀ lt.le (by positivity)
  refine ⟨L * t, fun i ↦ ((L : ℤ) * z i).toNat, Nat.mul_pos hL ht, hj, dvd_mul_right ..,
    fun i ↦ ?_⟩
  have err : |(↑(L * t) : ℝ) / n * m i - ((L : ℤ) * z i : ℤ)| < min 1 ε := by
    have eq : (↑(L * t) : ℝ) / n * m i - ((L : ℤ) * z i : ℤ) =
        L * ((t : ℝ) * ((m i : ℝ) / n) - z i) := by
      push_cast
      ring
    rw [eq, abs_mul, abs_of_pos hl]
    exact (mul_lt_mul_of_pos_left (approx i) hl).trans fine
  obtain ⟨lo,hi⟩ := count_bounds (by positivity)
    (mul_le_of_le_one_left (Nat.cast_nonneg (m i)) upper) (lt_min_iff.mp err).1
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg lo]
    exact dvd_mul_right ..
  have cast : (((L : ℤ) * z i).toNat : ℝ) = (((L : ℤ) * z i : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg lo]
  rw [cast]
  exact (lt_min_iff.mp err).2.le

end GroupOptimization.GeneralDeltaIP.Gain
