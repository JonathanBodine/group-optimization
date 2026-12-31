import GeneralDeltaChallenges.Market

/-! # Geometric decay of the remaining profit

The quadratic P(r) = r² + 4r + 10 satisfies 3P(r) - 2P(r+1) = r².
Starting at P(0) = 10 gives an explicit scale at which repeated
losses by a factor of two thirds dominate the linear pin budget.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Market

private theorem quadratic (r : ℕ) :
    (2 : ℤ)^r * ((r : ℤ)^2 + 4*r + 10) ≤ 10 * 3^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ (3 : ℤ)]
    have nn : 0 ≤ (2 : ℤ)^r * (r : ℤ)^2 := by positivity
    linarith

theorem scales (b : ℕ) (hb : 1 ≤ b) :
    ∃ r : ℕ, 5 ≤ r ∧ (2 : ℤ)^r * (4*(b : ℤ)*r+1) < 3^r := by
  let r := 40*b
  refine ⟨r,by unfold r; omega,?_⟩
  have gap : 10 * (4*(b : ℤ)*r+1) < (r : ℤ)^2 + 4*r + 10 := by
    unfold r
    push_cast
    linarith [show 1 ≤ (b : ℤ) by exact_mod_cast hb]
  have strict := (mul_lt_mul_of_pos_left gap (show 0 < (2 : ℤ)^r by positivity)).trans_le
    (quadratic r)
  linarith

theorem grow {b r : ℕ} {v : ℕ → ℤ}
    (step : ∀ j : ℕ, j+b ≤ 4*b*r → 3*v (j+b) ≤ 2*v j) (pos : 0 < v (4*b*r))
    (big : (2 : ℤ)^r * (4*(b : ℤ)*r+1) < 3^r) :
    (4*(b : ℤ)*r+1)*v (4*b*r) < v (3*b*r) := by
  have endpt : 3*b*r + r*b = 4*b*r := by ring
  have decay (i : ℕ) (hi : i ≤ r) :
      3^i * v (3*b*r + i*b) ≤ 2^i * v (3*b*r) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have idx : 3*b*r + (i+1)*b = 3*b*r + i*b + b := by ring
      have bound : 3*b*r + i*b + b ≤ 4*b*r := by
        rw [← idx, ← endpt]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
      have one := mul_le_mul_of_nonneg_left (step _ bound)
        (show 0 ≤ (3 : ℤ)^i by positivity)
      have prev := ih (Nat.le_of_succ_le hi)
      rw [idx, pow_succ, pow_succ (2 : ℤ)]
      linarith
  have le := decay r le_rfl
  rw [endpt] at le
  have strict := (mul_lt_mul_of_pos_right big pos).trans_le le
  rw [mul_assoc] at strict
  exact lt_of_mul_lt_mul_left strict (by positivity)

end GroupOptimization.GeneralDeltaIP.Stable.Market
