import GeneralDeltaChallenges.RankLift
import GeneralDeltaIP.BasicLift.Results

/-! # A support-preserving integral preimage at a smaller scale

Dividing all readings before the basic lift makes the smaller modulus
available after restriction, regardless of how much rank is lost.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r d L : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)} {x : Fin N → ℝ} {p : Fin r → ℤ}

theorem BoundedStack.minors (s : BoundedStack T W d) :
    MaxMinors (fromRows T W) d := ⟨s.pivot,s.bound⟩

theorem stacked_reading (hT : realMatrix T *ᵥ x = 0)
    (hW : realMatrix W *ᵥ x = (L : ℝ) • realGain p) :
    realMatrix (fromRows T W) *ᵥ x =
      (fun j ↦ ((Sum.elim (0 : Fin h → ℤ) ((L : ℤ) • p) j : ℤ) : ℝ)) := by
  funext j
  cases j with
  | inl i =>
    change (realMatrix T *ᵥ x) i = _
    simp [hT]
  | inr i =>
    change (realMatrix W *ᵥ x) i = _
    simp [hW,realGain]

theorem split_reading
    (h : realMatrix (fromRows T W) *ᵥ x =
      (fun j ↦ ((Sum.elim (0 : Fin h → ℤ) ((L : ℤ) • p) j : ℤ) : ℝ))) :
    realMatrix T *ᵥ x = 0 ∧ realMatrix W *ᵥ x = (L : ℝ) • realGain p := by
  constructor
  · funext i
    have he := congrFun h (.inl i)
    simp only [Sum.elim_inl,Pi.zero_apply,Int.cast_zero] at he
    exact he
  funext i
  have he := congrFun h (.inr i)
  simp only [Sum.elim_inr,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast] at he
  exact he

theorem BoundedStack.divide (s : BoundedStack T W d) (hL : 0 < L) (hx : On F x)
    (hT : realMatrix T *ᵥ x = 0)
    (hW : realMatrix W *ᵥ x = ((L * d.factorial : ℕ) : ℝ) • realGain p) :
    ∃ z : Fin N → ℤ, On F z ∧ T *ᵥ z = 0 ∧ W *ᵥ z = (d.factorial : ℤ) • p := by
  let k := L * d.factorial
  have hk : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hL (Nat.factorial_pos d)).ne'
  let y := (k : ℝ)⁻¹ • x
  have hy : On F y := fun i hi ↦ by simp [y,hx i hi]
  have eq : realMatrix (fromRows T W) *ᵥ y =
      (fun j ↦ ((Sum.elim (0 : Fin h → ℤ) p j : ℤ) : ℝ)) := by
    have ht : realMatrix T *ᵥ y = 0 := by simp [y,mulVec_smul,hT]
    have hw : realMatrix W *ᵥ y = (1 : ℕ) • realGain p := by
      unfold y
      rw [mulVec_smul,hW,inv_smul_smul₀ hk,one_smul]
    simpa using stacked_reading (L := 1) (p := p) ht (by simpa using hw)
  obtain ⟨z,hz,he⟩ := basicLift _ s.minors F y (Sum.elim 0 p) hy eq
  rw [fromRows_mulVec] at he
  refine ⟨z,hz,funext fun i ↦ ?_,funext fun i ↦ ?_⟩
  · simpa using congrFun he (.inl i)
  exact congrFun he (.inr i)

end GroupOptimization.GeneralDeltaIP.Gain
