import GeneralDeltaChallenges.GainHull
import GeneralDeltaIP.GainSteps.Results

/-!
# An arithmetic progression between a residue word and a word

If the difference is divisible by 2Q+1, move Q steps towards the
second word. The new word remains in the prescribed residue.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r B Q : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)} {p z v : Fin r → ℤ}

theorem WordGain.move (hp : WordGain T W F ((Q : ℤ) • p)) (hv : WordGain T W F v)
    (eq : (Q : ℤ) • p + ((2 * Q + 1 : ℕ) : ℤ) • z = v)
    (split : Splits T W B) (hB : 0 < B) (hq : B * B.factorial ∣ Q) (pos : 0 < Q) :
    realGain ((Q : ℤ) • p) + (Q : ℝ) • realGain z ∈ sites T W F Q := by
  obtain ⟨x,hx,bx,tx,wx⟩ := hp
  obtain ⟨y,hy,by',ty,wy⟩ := hv
  have diff : W *ᵥ (y - x) = ((2 * Q + 1 : ℕ) : ℤ) • z := by
    rw [mulVec_sub,wy,wx,← eq,add_sub_cancel_left]
  have le := Nat.le_of_dvd pos hq
  obtain ⟨u,tu,wu,sub⟩ := split.advance_multiple hB (y - x) z (2*Q+1) Q
    (by rw [mulVec_sub,tx,ty,sub_self]) diff ((dvd_mul_left ..).trans hq) (by omega)
  refine ⟨p+z,⟨x+u,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    have b := sub i
    simp only [Pi.sub_apply,hx i hi,hy i hi] at b
    rw [Pi.add_apply,hx i hi]
    omega
  · intro i
    have b := sub i
    rw [Pi.sub_apply] at b
    have := bx i
    have := by' i
    rw [Pi.add_apply]
    omega
  · rw [mulVec_add,tx,tu,add_zero]
  · rw [mulVec_add,wx,wu,smul_add]
  ext
  simp [realGain,mul_add]

end GroupOptimization.GeneralDeltaIP.Gain
