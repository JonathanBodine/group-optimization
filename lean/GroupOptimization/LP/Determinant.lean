module

public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# A determinant bound by one natural power

A square integral matrix with entries bounded by M has determinant
of magnitude at most ((n+1)M)^n. The bound also covers the unique
empty determinant. In the LP perturbation program it only takes a
loop of length n to evaluate the power.
-/

namespace GroupOptimization.LP

public theorem det_power_bound {n M : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ)
    (hz : ∀ i j, (Z i j).natAbs ≤ M) : Z.det.natAbs ≤ ((n+1)*M)^n := by
  have he (i j : Fin n) : |Z i j| ≤ (M : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hz i j
  have h := Matrix.det_le (abv := AbsoluteValue.abs) he
  change |Z.det| ≤ (Fintype.card (Fin n)).factorial •
    (M : ℤ) ^ Fintype.card (Fin n) at h
  rw [Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at h
  have hh : Z.det.natAbs ≤ n.factorial * M ^ n := by exact_mod_cast h
  rw [mul_pow]
  exact hh.trans (Nat.mul_le_mul_right _
    ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.le_succ n) n)))

end GroupOptimization.LP
