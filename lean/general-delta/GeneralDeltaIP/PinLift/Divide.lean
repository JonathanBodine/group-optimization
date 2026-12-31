import GeneralDeltaChallenges.Frame
import GeneralDeltaIP.ThinLift.Divide

/-! # Supported integral representatives of divisible readings

An integral pivot lift of the rescaled real point clears the factorial
without spending the modulus needed by the solver.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

theorem Frame.divide {N h r d L : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)} {x : Fin N → ℝ} {p : Fin r → ℤ}
    (s : Frame T W d) (hL : 0 < L) (hx : On F x)
    (hT : realMatrix T *ᵥ x = 0)
    (hW : realMatrix W *ᵥ x = ((L * d.factorial : ℕ) : ℝ) • realGain p) :
    ∃ z : Fin N → ℤ, On F z ∧ T *ᵥ z = 0 ∧ W *ᵥ z = (d.factorial : ℤ) • p := by
  let k := L * d.factorial
  have hk : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hL (Nat.factorial_pos d)).ne'
  let y := (k : ℝ)⁻¹ • x
  have hy : On F y := fun i hi ↦ by simp [y, hx i hi]
  have ht : realMatrix T *ᵥ y = 0 := by simp [y, mulVec_smul, hT]
  have hw : realMatrix W *ᵥ y = realGain p := by
    unfold y
    rw [mulVec_smul, hW, inv_smul_smul₀ hk]
  have eq : realMatrix (fromRows T W) *ᵥ y =
      (fun j ↦ ((Sum.elim (0 : Fin h → ℤ) p j : ℤ) : ℝ)) := by
    simpa using stacked_reading (L := 1) (p := p) ht (by simpa using hw)
  obtain ⟨z, hz, he⟩ := basicLift _ s.joint F y (Sum.elim 0 p) hy eq
  rw [fromRows_mulVec] at he
  refine ⟨z, hz, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · simpa using congrFun he (.inl i)
  exact congrFun he (.inr i)

end GroupOptimization.GeneralDeltaIP.Gain
