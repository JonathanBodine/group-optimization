import GeneralDeltaChallenges.RankLift

/-! # Transporting kernel constraints along rational row inclusions

The rational rows annihilating a fixed real vector form a rational
subspace. A joint row span is contained in this subspace exactly when
both blocks annihilate the vector.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h t k : ℕ}

private def nullRows (x : Fin N → ℝ) : Submodule ℚ (Fin N → ℚ) where
  carrier := {y | (fun j ↦ (y j : ℝ)) ⬝ᵥ x = 0}
  zero_mem' := by simp [dotProduct]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq,Pi.add_apply,Rat.cast_add,dotProduct,add_mul,
      Finset.sum_add_distrib] at ha hb ⊢
    rw [ha,hb,add_zero]
  smul_mem' := by
    intro c y hy
    simp only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,Rat.cast_mul,dotProduct,
      mul_assoc,← Finset.mul_sum] at hy ⊢
    rw [hy,mul_zero]

private theorem nullRows_iff {A : Matrix (Fin h) (Fin N) ℤ} {x : Fin N → ℝ} :
    Cap.rowSpace A ≤ nullRows x ↔ realMatrix A *ᵥ x = 0 := by
  have row (i : Fin h) : (overQ A).row i ∈ nullRows x ↔ (realMatrix A *ᵥ x) i = 0 := by
    change (fun j ↦ ((A i j : ℚ) : ℝ)) ⬝ᵥ x = 0 ↔ (fun j ↦ (A i j : ℝ)) ⬝ᵥ x = 0
    simp
  constructor
  · intro le
    exact funext fun i ↦ (row i).mp (le (Submodule.subset_span ⟨i,rfl⟩))
  intro eq
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (row i).mpr (congrFun eq i)

theorem real_kernel_mono {A : Matrix (Fin h) (Fin N) ℤ} {B : Matrix (Fin k) (Fin N) ℤ}
    (h : Cap.rowSpace A ≤ Cap.rowSpace B) {x : Fin N → ℝ}
    (zero : realMatrix B *ᵥ x = 0) : realMatrix A *ᵥ x = 0 :=
  nullRows_iff.mp (h.trans (nullRows_iff.mpr zero))

theorem combined_kernel_mono {A : Matrix (Fin h) (Fin N) ℤ}
    {B : Matrix (Fin t) (Fin N) ℤ} {C : Matrix (Fin k) (Fin N) ℤ}
    (h : Cap.rowSpace A ≤ Cap.rowSpace B ⊔ Cap.rowSpace C) {x : Fin N → ℝ}
    (top : realMatrix B *ᵥ x = 0) (bottom : realMatrix C *ᵥ x = 0) :
    realMatrix A *ᵥ x = 0 :=
  nullRows_iff.mp (h.trans (sup_le (nullRows_iff.mpr top) (nullRows_iff.mpr bottom)))

private theorem cast_kernel {A : Matrix (Fin h) (Fin N) ℤ} {x : Fin N → ℤ} :
    realMatrix A *ᵥ realGain x = 0 ↔ A *ᵥ x = 0 := by
  have cast : realMatrix A *ᵥ realGain x = realGain (A *ᵥ x) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec A x i).symm
  rw [cast]
  simp [realGain,funext_iff]

theorem int_combined_kernel_mono {A : Matrix (Fin h) (Fin N) ℤ}
    {B : Matrix (Fin t) (Fin N) ℤ} {C : Matrix (Fin k) (Fin N) ℤ}
    (h : Cap.rowSpace A ≤ Cap.rowSpace B ⊔ Cap.rowSpace C) {x : Fin N → ℤ}
    (top : B *ᵥ x = 0) (bottom : C *ᵥ x = 0) : A *ᵥ x = 0 :=
  cast_kernel.mp (combined_kernel_mono h (cast_kernel.mpr top) (cast_kernel.mpr bottom))

end GroupOptimization.GeneralDeltaIP.Gain
