import GeneralDeltaChallenges.LiftBox
import GeneralDeltaIP.PivotExtension.Results

/-! # Completing a nonsingular submatrix on an arbitrary subset of rows -/

namespace GroupOptimization.GeneralDeltaIP.Gain.RestrictionMinor

open Matrix GroupConstrainedIP.MinorBounds

variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] {N d : ℕ}

theorem extend (A : Matrix I (Fin N) ℤ) (h : MaxMinors A d)
    (e : J ⊕ R ≃ I) (K : J → Fin N)
    (hk : (A.submatrix (e ∘ Sum.inl) K).det ≠ 0) :
    ∃ L : R → Fin N, (A.submatrix e (Sum.elim K L)).det ≠ 0 := by
  let M := A.map (Int.castRingHom ℚ)
  have full : LinearIndependent ℚ M.row := by
    obtain ⟨U, hu⟩ := h.pivot
    apply (independent_iff_square Mᵀ).mpr
    refine ⟨U, ?_⟩
    rw [← transpose_submatrix, det_transpose]
    change ((A.submatrix id U).map fun x ↦ (x : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hu
  let Z := M.submatrix (e ∘ Sum.inl) id
  let X := M.submatrix (e ∘ Sum.inr) id
  have hz : (Z.submatrix id K).det ≠ 0 := by
    change ((A.submatrix (e ∘ Sum.inl) K).map fun x ↦ (x : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hk
  have eq : fromRows Z X = M.submatrix e id := by
    ext (i | i) j <;> rfl
  have hi : LinearIndependent ℚ (fromRows Z X).row := by
    rw [eq]
    exact full.comp e e.injective
  obtain ⟨L, hl⟩ := Intersection.extend_pivot Z X K hz hi
  rw [eq] at hl
  change ((A.submatrix e (Sum.elim K L)).map fun x ↦ (x : ℚ)).det ≠ 0 at hl
  rw [← Int.cast_det] at hl
  exact ⟨L, by exact_mod_cast hl⟩

end GroupOptimization.GeneralDeltaIP.Gain.RestrictionMinor
