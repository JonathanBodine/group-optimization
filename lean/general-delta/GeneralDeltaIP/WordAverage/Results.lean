import GeneralDeltaIP.WordAverage.Decompose
import GeneralDeltaIP.ThinLift.Divide

/-! # Realizing an integral reading as the average of binary kernel words -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

/-- Clear the denominators of a box vertex without changing the reading
except for the common scale factor. -/
private theorem scaled_box {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J (Fin N) ℤ} (hm : MaxMinors A d) (x : Fin N → ℝ) (b : J → ℤ)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (he : realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ))) :
    ∃ z : Fin N → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ (d.factorial : ℤ)) ∧
      A *ᵥ z = (d.factorial : ℤ) • b := by
  obtain ⟨u, _, bu, hu, _, den⟩ := basicBox A hm univ ∅ x b
    (fun i hi ↦ (hi (mem_univ i)).elim) box he
  choose z hz using den
  refine ⟨z, fun i ↦ ?_, ?_⟩
  · have hp : 0 ≤ (d.factorial : ℝ) := Nat.cast_nonneg _
    have lo := mul_nonneg hp (bu i).1
    have hi := mul_le_of_le_one_right hp (bu i).2
    rw [hz] at lo hi
    exact_mod_cast And.intro lo hi
  · have eq : realGain z = (d.factorial : ℝ) • u := funext fun i ↦ (hz i).symm
    have cast : realMatrix A *ᵥ realGain z = fun j ↦ ((A *ᵥ z) j : ℝ) :=
      funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A z j).symm
    rw [eq, mulVec_smul, hu] at cast
    funext j
    have h := congrFun cast.symm j
    simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
    exact_mod_cast h

/-- The stacked bound controls the number of words. Only the top
equations must hold separately for every word in the decomposition. -/
theorem average_words (s : BoundedStack T W d) (x : Fin N → ℝ) (v : Fin r → ℤ)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (ht : realMatrix T *ᵥ x = 0)
    (hw : realMatrix W *ᵥ x = realGain v) :
    ∃ y : Fin d.factorial → Fin N → ℤ, (∀ j i, y j i = 0 ∨ y j i = 1) ∧
      (∀ j, T *ᵥ y j = 0) ∧ ∑ j, W *ᵥ y j = (d.factorial : ℤ) • v := by
  obtain ⟨z, bz, hz⟩ := scaled_box s.minors x (Sum.elim 0 v) box
    (by simpa using stacked_reading (L := 1) (p := v) ht (by simpa using hw))
  rw [fromRows_mulVec] at hz
  have htz : T *ᵥ z = 0 := funext fun i ↦ by simpa using congrFun hz (.inl i)
  obtain ⟨y, hy, hty, he⟩ := decompose_words s.tu s.full z htz bz
  refine ⟨y, hy, hty, ?_⟩
  rw [← mulVec_sum, he]
  exact funext fun i ↦ congrFun hz (.inr i)

end GroupOptimization.GeneralDeltaIP.Gain
