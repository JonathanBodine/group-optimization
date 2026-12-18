import GroupOptimization.Circuits.Height

/-!
# Coordinate orthogonality

The scalar product is the ordinary coordinate dot product, irrespective
of the normed-space instance on functions. Orthogonality to the span of
integral columns is an integral homogeneous system.
-/

namespace GroupOptimization.Circuits

open Matrix Module

variable {ι : Type} [Fintype ι] {r s : ℕ}
variable {A : Matrix ι (Fin r) ℤ} {B : Matrix ι (Fin s) ℤ}
variable {U : Submodule ℝ (ι → ℝ)}

/-- Orthogonal complement for the coordinate pairing. -/
def orth (U : Submodule ℝ (ι → ℝ)) : Submodule ℝ (ι → ℝ) where
  carrier := {x | ∀ y ∈ U, x ⬝ᵥ y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z hz
    rw [add_dotProduct, hx z hz, hy z hz, add_zero]
  smul_mem' := by
    intro a x hx y hy
    rw [smul_dotProduct, hx y hy, smul_zero]

theorem orth_columns (A : Matrix ι (Fin r) ℤ) : orth (columns A) = null Aᵀ := by
  ext x
  change (∀ y ∈ columns A, x ⬝ᵥ y = 0) ↔ (realMat A)ᵀ *ᵥ x = 0
  rw [mulVec_transpose]
  constructor
  · intro h
    ext i
    apply h
    rw [columns, range_mulVecLin]
    exact Submodule.subset_span ⟨i, rfl⟩
  · rintro h _ ⟨z, rfl⟩
    rw [mulVecLin_apply, dotProduct_mulVec, h, zero_dotProduct]

theorem Stable.orth (h : Stable U) : Stable (GroupOptimization.Circuits.orth U) := by
  obtain ⟨_, A, _, rfl⟩ := h.frame
  rw [orth_columns]
  exact stable_null _

theorem orth_dim (A : Matrix ι (Fin r) ℤ) :
    finrank ℝ (columns A) + finrank ℝ (orth (columns A)) = Fintype.card ι := by
  classical
  rw [orth_columns]
  change (realMat A).rank + finrank ℝ (LinearMap.ker (realMat A)ᵀ.mulVecLin) = _
  rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_pi]

theorem orth_mul (h : columns B ≤ orth (columns A)) : Aᵀ * B = 0 := by
  ext i j
  have hb : (realMat B).col j ∈ columns B := by
    rw [columns, range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hc : realVec (B.col j) ∈ null Aᵀ := orth_columns A ▸ h hb
  exact congrFun (mem_null.mp hc) i

end GroupOptimization.Circuits
