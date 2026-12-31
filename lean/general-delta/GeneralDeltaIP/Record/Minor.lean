import GeneralDeltaChallenges.Record
import GeneralDeltaIP.Schur.Determinant

/-! # Reading a residual coordinate with one pivot replacement

Choose the exterior public and private pivots, replacing the public
pivot at the requested position by one column from the other panel.
After the private Schur step the upper-right block is zero, and the
upper-left block is the identity with a single replaced column.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Panel

open Matrix Schur

variable {X Y : Type} {t : ℕ} (P : Panel X t) (Q : Panel Y t)

theorem residual_minor (he : Q.Exterior) (I : Fin P.p → X)
    (hI : (P.A.submatrix id I).det ≠ 0) (x : X) (i : Fin t) :
    ∃ f : Fin P.p ⊕ (Fin t ⊕ Fin Q.p) → X ⊕ Y,
      ((P.matrix Q).submatrix id f).det =
        (P.A.submatrix id I).det * residual P.A P.B I i x := by
  obtain ⟨H, hH⟩ := he
  let R := residual P.A P.B I
  let g : Fin t → X ⊕ Y := fun j => if j = i then .inl x else .inr (H j)
  let f := Sum.elim g (Sum.inr ∘ Q.I)
  let N := remaining P.A P.B (fromRows Q.B Q.A) I
  have heq : N.submatrix id f =
      fromBlocks ((1 : Matrix (Fin t) (Fin t) ℚ).updateCol i (R.col x)) 0
        (N.submatrix Sum.inr g) (1 : Matrix (Fin Q.p) (Fin Q.p) ℚ) := by
    ext (k | k) (j | j)
    · rw [fromBlocks_apply₁₁, updateCol_apply]
      by_cases hj : j = i
      · simp [f, g, hj, N, remaining, R]
      · rw [ite_eq_right hj, ← hH]
        simp [f, g, hj, N, remaining]
    · exact congrArg (fun M => M k j) Q.clear
    · rfl
    · exact congrArg (fun M => M k j) Q.pivot
  refine ⟨Sum.elim (Sum.inl ∘ I) f, ?_⟩
  rw [matrix, det_block _ _ _ _ _ hI, heq, det_fromBlocks_zero₁₂, det_one, mul_one,
    ← cramer_apply, cramer_one]
  rfl

end GroupOptimization.GeneralDeltaIP.Panel
