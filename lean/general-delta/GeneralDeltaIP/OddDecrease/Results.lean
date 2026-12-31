import GeneralDeltaChallenges.OddPivot
import GeneralDeltaIP.Cap.Bounds

/-! # Descent of the binary valuation under a chart pivot -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open Matrix Function Cap GroupConstrainedIP

variable {r n : ℕ}

private theorem valid_iff (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :
    valid H I ↔ normalized H I ≠ 0 := by
  rw [normalized_ne_zero_iff, magnitude, Int.natAbs_ne_zero,
    ← Int.cast_ne_zero (α := ℚ), Int.cast_det]
  rfl

theorem cost_le (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) (v : valid H I) :
    cost H I ≤ Nat.log 2 (normalized H I) :=
  Nat.le_log_of_pow_le (by decide)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ((valid_iff H I).mp v))
      (Nat.ordProj_dvd _ _))

private theorem valuation_drop {a b : ℕ} {q : ℚ} (ha : a ≠ 0) (hq : bad q)
    (eq : a * q.num.natAbs = b * q.den) :
    b ≠ 0 ∧ b.factorization 2 < a.factorization 2 := by
  have odd : ¬ 2 ∣ q.num.natAbs :=
    Nat.prime_two.coprime_iff_not_dvd.mp (q.reduced.of_dvd_right hq).symm
  have hn : q.num.natAbs ≠ 0 := fun h ↦ odd (h.symm ▸ dvd_zero 2)
  have hb : b ≠ 0 := left_ne_zero_of_mul (eq ▸ mul_ne_zero ha hn : b * q.den ≠ 0)
  have val := congrArg (fun x : ℕ ↦ x.factorization 2) eq
  simp only [Nat.factorization_mul ha hn, Nat.factorization_mul hb q.den_ne_zero,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd odd, add_zero] at val
  exact ⟨hb, val.symm ▸ Nat.lt_add_of_pos_right
    (Nat.prime_two.factorization_pos_of_dvd q.den_ne_zero hq)⟩

theorem decrease_of (ratio : Ratio) : Decrease := by
  intro r n H I v i j h
  obtain ⟨nz, eq⟩ := ratio H I v
  obtain ⟨fresh, drop⟩ := valuation_drop nz h (eq i j)
  exact ⟨(valid_iff H _).mpr fresh, drop⟩

end GroupOptimization.GeneralDeltaIP.OddPivot
