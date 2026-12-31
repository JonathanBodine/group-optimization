import GeneralDeltaChallenges.PortFundamental

/-! # Reading circuits in a Schur complement -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

theorem clear : Clear := by
  intro E _ p t A B I basis
  have ident : (Schur.residual A B I).submatrix id I = 0 := by
    unfold Schur.residual
    simp only [submatrix_sub,Pi.sub_apply]
    rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr basis),Matrix.mul_one,sub_self]
  have zero (i) : (Schur.residual A B I).col (I i) = 0 :=
    funext fun j ↦ congrArg (fun Z ↦ Z j i) ident
  have agree (x) (hx : x ∈ dependencies A) : Schur.residual A B I *ᵥ x = B *ᵥ x := by
    change A *ᵥ x = 0 at hx
    rw [Schur.residual,sub_mulVec,← Matrix.mulVec_mulVec,hx,mulVec_zero,sub_zero]
  refine ⟨zero,agree,?_⟩
  intro j x hx onb
  rw [← agree x hx]
  ext i
  unfold mulVec dotProduct
  rw [Finset.sum_eq_single j]
  · simp [onb.1]
  · intro k _ ne
    by_cases h : x k = 0
    · rw [h,mul_zero]
    obtain ⟨u,rfl⟩ := (onb.2.2 (show k ∈ support x from h)).resolve_left ne
    exact mul_eq_zero_of_left (congrFun (zero u) i) _
  simp

end GroupOptimization.GeneralDeltaIP.PortMinor
