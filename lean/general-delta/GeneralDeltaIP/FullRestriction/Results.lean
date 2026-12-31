import GeneralDeltaIP.FullRestriction.Basic
import GeneralDeltaIP.RestrictionMinor.Results

/-!
# Preserving every gain row on a restriction of full gain rank

Reconstruct the original restricted stack by an integral block matrix
that fixes the gain rows. The restriction minor bound then applies to
the selected rows with the original determinant bound.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Cap

variable {N h r d t : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

private theorem bound_selected (s : BoundedStack T W d) (F : Finset (Fin N))
    (f : Fin t ↪ Fin h) (C : Matrix (Fin h) (Fin t) ℤ)
    (eq : restrictCols F T = C * (restrictCols F T).submatrix f id)
    (I : Fin t ⊕ Fin r → Fin F.card) :
    ((fromRows ((restrictCols F T).submatrix f id) (restrictCols F W)).submatrix id I).det.natAbs
      ≤ d := by
  let U := (restrictCols F T).submatrix f id
  let V := restrictCols F W
  let g := f.sumMap (Function.Embedding.refl (Fin r))
  let K := F.orderEmbOfFin rfl ∘ I
  let P : Matrix (Fin h ⊕ Fin r) (Fin t ⊕ Fin r) ℤ := fromBlocks C 0 0 1
  have mult : fromRows (restrictCols F T) V = P * fromRows U V := by
    unfold P
    rw [fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, Matrix.one_mul, zero_add,
      add_zero]
    exact congrArg (fun H ↦ fromRows H V) eq
  have orig : (fromRows T W).submatrix id K = (fromRows (restrictCols F T) V).submatrix id I := by
    ext (i | i) j <;> rfl
  have sel : (fromRows T W).submatrix g K = (fromRows U V).submatrix id I := by
    ext (i | i) j <;> rfl
  have fact : (fromRows T W).submatrix id K = P * (fromRows T W).submatrix g K := by
    rw [orig, mult, sel, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
  have bound := restriction_minor (fromRows T W) ⟨s.pivot, s.bound⟩ g K P fact
  rw [sel] at bound
  exact bound

theorem fullRestriction : FullRestriction := by
  intro N h r d T W s F rank
  obtain ⟨t, f, basis⟩ := exists_presentation_submatrix (restrictCols F T)
  let U := (restrictCols F T).submatrix f id
  have tu : U.IsTotallyUnimodular := (s.tu.submatrix id (F.orderEmbOfFin rfl)).submatrix f id
  obtain ⟨C, he⟩ := FullRestriction.integral_factor tu basis
  exact ⟨t, U, basis.2, tu, basis.1, FullRestriction.pivot (restrictCols F W) basis rank,
    bound_selected s F f C he⟩

end GroupOptimization.GeneralDeltaIP.Gain
