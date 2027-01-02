import TrimodularIP.Reduction.Compress

/-! # The numerical weight bound of §2.1

The finite test construction supplies the claimed magnitude and signs.
No running-time bound for constructing the witness is asserted here. -/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP.Short

theorem cap_le (n N : ℕ) (h : 1 ≤ N) :
    WeightCap n N ≤ 2 ^ (4*n^3) * N ^ (n*(n+2)) := by
  have hn := (Nat.lt_two_pow_self (n := n)).le
  have hf : n.factorial ≤ (2^n)^n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hn n)
  have he : n + n*n + n ≤ 4*n^3 := by
    by_cases hz : n = 0
    · simp [hz]
    have h₁ := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hz)
    have h₂ := Nat.le_mul_of_pos_right (n*n) (Nat.pos_of_ne_zero hz)
    rw [pow_succ, sq]
    omega
  calc
    _ ≤ 2^n * ((2^n)^n * (2*N)^n) :=
      Nat.mul_le_mul hn (Nat.mul_le_mul hf (Nat.pow_le_pow_left (by omega) n))
    _ = 2^(n + n*n + n) * N^n := by rw [mul_pow, pow_add, pow_add, pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he)
      (Nat.pow_le_pow_right h (Nat.le_mul_of_pos_right n (by omega)))

theorem bounded_witness {n N : ℕ} (w : Fin n → ℤ) (h : 1 ≤ N) :
    ∃ u : Fin n → ℤ, (∀ j, (u j).natAbs ≤ 2 ^ (4*n^3) * N ^ (n*(n+2))) ∧
      Preserves w u N := by
  obtain ⟨u, hu, hp⟩ := compress_exists w N
  exact ⟨u, fun j ↦ (hu j).trans (cap_le n N h), hp⟩

end GroupOptimization.TrimodularIP.Short
