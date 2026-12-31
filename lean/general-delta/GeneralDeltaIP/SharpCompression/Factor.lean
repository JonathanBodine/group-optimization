import GeneralDeltaChallenges.IntegralCompression
import GeneralDeltaIP.Nested.Results
import GeneralDeltaIP.ThinTransport.Results

/-! # Expressing the original gains in an extended integral basis

An integral row in the joint space has integral coordinates in the
extended basis. The first block of coordinates vanishes when evaluated
on a solution of the equations, over both the integers and the reals.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.SharpCompression

open Matrix Module Cap Saturation

variable {N h r t s : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
    {U : Matrix (Fin t) (Fin N) ℤ} {V : Matrix (Fin s) (Fin N) ℤ}

theorem factor (B : Basis (Fin t ⊕ Fin s) ℤ (integralPoints (rowSpace T ⊔ rowSpace W)))
    (split : fromRows U V = Matrix.of fun i ↦ (B i).val) :
    ∃ (A : Matrix (Fin r) (Fin t) ℤ) (C : Matrix (Fin r) (Fin s) ℤ), W = A * U + C * V := by
  have mem (i) : W.row i ∈ integralPoints (rowSpace T ⊔ rowSpace W) :=
    show (overQ W).row i ∈ rowSpace T ⊔ rowSpace W from
      Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  let R := Matrix.of fun i j ↦ B.repr ⟨W.row i, mem i⟩ j
  have eq : W = R * fromRows U V := by
    rw [split]
    ext i j
    have he := congrArg (integralPoints (rowSpace T ⊔ rowSpace W)).subtype
      (B.sum_repr ⟨W.row i, mem i⟩)
    rw [map_sum] at he
    simpa [Matrix.mul_apply, R, Finset.sum_apply] using (congrFun he j).symm
  refine ⟨R.submatrix id Sum.inl, R.submatrix id Sum.inr, eq.trans ?_⟩
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem restrict (top : rowSpace U = rowSpace T)
    {A : Matrix (Fin r) (Fin t) ℤ} {C : Matrix (Fin r) (Fin s) ℤ} (eq : W = A * U + C * V) :
    (∀ x : Fin N → ℤ, T *ᵥ x = 0 → W *ᵥ x = C *ᵥ (V *ᵥ x)) ∧
    (∀ x : Fin N → ℝ, realMatrix T *ᵥ x = 0 →
        realMatrix W *ᵥ x = realMatrix C *ᵥ (realMatrix V *ᵥ x)) := by
  constructor
  · intro x hx
    have zero : U *ᵥ x = 0 := int_combined_kernel_mono (top.le.trans le_sup_left) hx hx
    rw [eq, add_mulVec, ← mulVec_mulVec, zero, mulVec_zero, zero_add, mulVec_mulVec]
  intro x hx
  have zero := real_kernel_mono top.le hx
  have cast : realMatrix W = realMatrix A * realMatrix U + realMatrix C * realMatrix V := by
    rw [eq, realMatrix, Matrix.map_add, Matrix.map_mul, Matrix.map_mul]
    · rfl
    exact map_add _
  rw [cast, add_mulVec, ← mulVec_mulVec, zero, mulVec_zero, zero_add, mulVec_mulVec]

end GroupOptimization.GeneralDeltaIP.Gain.SharpCompression
