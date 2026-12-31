import GeneralDeltaIP.ClassStep.Scale
import GeneralDeltaIP.ScaledFace.Results

/-!
# Returning from the amplified gain in the wide case

Interior replacement multiplies the original gain by C times q.
Scaled recovery cancels C. The surviving factor q is at least two,
allowing a conformal cut from qM back to M.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {P Q : Family} {a d C B N h r L J k M : ℕ}
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

namespace ClassStep

theorem wide {q : ℕ} (hq : 2 ≤ q) (hb : 0 < B) (split : Splits T W B)
    (batch : B * B.factorial ∣ M) (hm : 0 < M) (dvd : J ∣ M)
    {F : Finset (Fin N)} {x : Fin N → ℝ} {p : Fin r → ℤ}
    (gain : realMatrix W *ᵥ x = (((C*q)*M : ℕ) : ℝ) • realGain p)
    (solve : ∀ v : Fin r → ℤ,
      realMatrix W *ᵥ x = (C : ℝ) • realGain ((J : ℤ) • v) → WordGain T W F ((J : ℤ) • v)) :
    ∃ u : Fin N → ℤ, (∀ i, u i = 0 ∨ u i = 1) ∧ T *ᵥ u = 0 ∧ W *ᵥ u = (M : ℤ) • p := by
  obtain ⟨v, ve, _⟩ := change_modulus (dvd_mul_of_dvd_right dvd q) p
  obtain ⟨z, _, bits, ker, val⟩ := solve v (by
    rw [ve, realGain_scale, gain, Nat.mul_assoc, Nat.cast_mul C, mul_smul])
  have large : B * B.factorial + M ≤ q * M := by
    have le := Nat.le_of_dvd hm batch
    exact (Nat.add_le_add_right le M).trans ((two_mul M).ge.trans (Nat.mul_le_mul_right M hq))
  obtain ⟨u, ut, uw, sub⟩ := split.advance_multiple hb z p (q*M) M ker (val.trans ve)
    ((dvd_mul_left ..).trans batch) large
  exact ⟨u, fun i ↦ by have := bits i; have := sub i; omega, ut, uw⟩

end ClassStep

end GroupOptimization.GeneralDeltaIP.Gain
