import TrimodularIP.Sites.TU
import GroupOptimization.Circuits.Duality

/-!
# TU kernels, column spaces and their duals

We use Paper II, Lemma E.2, including orthogonal invariance of normalized
maximal minors. A column basis chosen among the original columns of a TU
matrix has all its maximal minors bounded by one. This covers rectangular
and rank-deficient presentations, including the zero space.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Matrix Finset Module

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}

/-- A TU presentation of the column space gives a normalized minor
bound of one, with arbitrary finite column and row index types. -/
theorem mu_columns_le_one {A : Matrix ι κ ℤ} (ha : A.IsTotallyUnimodular) :
    mu (columns A) ≤ 1 := by
  classical
  obtain ⟨ν, g, hg, hs, hi⟩ := exists_linearIndependent' ℝ (realMat A).col
  let : Finite ν := Finite.of_injective g hg
  let := Fintype.ofFinite ν
  let e := (Fintype.equivFin ν).symm
  let B := A.submatrix id (g ∘ e)
  have hb : Full B := hi.comp e e.injective
  have he : columns B = columns A := by
    rw [columns, columns, range_mulVecLin, range_mulVecLin,
      show (realMat B).col = ((realMat A).col ∘ g) ∘ e by rfl,
      e.surjective.range_comp, hs]
  rw [← he, hb.mu_eq, height, normalizedMax]
  refine (Nat.div_le_self _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  have hm := (Matrix.isTotallyUnimodular_iff_fintype _).mp (ha.submatrix id (g ∘ e))
    (Fin (Fintype.card ν)) i id
  obtain ⟨s, heq⟩ := hm
  change ((B.submatrix i id).det).natAbs ≤ 1
  rw [← heq]
  cases s <;> decide

/-- Orthogonality for arbitrary finite types, extending the `Fin` version
of `Circuits.orth_columns`. -/
theorem orth_columns_eq_null (A : Matrix ι κ ℤ) : orth (columns A) = null Aᵀ := by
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

/-- Unit bound on normalized maximal minors for a TU kernel. -/
theorem mu_null_le_one {A : Matrix κ ι ℤ} (ha : A.IsTotallyUnimodular) :
    mu (null A) ≤ 1 := by
  have he := orth_columns_eq_null Aᵀ
  rw [transpose_transpose] at he
  rw [← he, ← mu_orth (stable_columns Aᵀ)]
  exact mu_columns_le_one ha.transpose

namespace UnitSpace

theorem of_mu (hs : Stable V) (hm : mu V ≤ 1) : UnitSpace V := by
  refine ⟨hs, fun q hq i ↦ ?_⟩
  have h := (circuit_bound hs hq i).trans hm
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

theorem of_columns {A : Matrix ι κ ℤ} (ha : A.IsTotallyUnimodular) :
    UnitSpace (columns A) :=
  of_mu (stable_columns A) (mu_columns_le_one ha)

theorem of_null {A : Matrix κ ι ℤ} (ha : A.IsTotallyUnimodular) :
    UnitSpace (null A) :=
  of_mu (stable_null A) (mu_null_le_one ha)

theorem of_orth_null {A : Matrix κ ι ℤ} (ha : A.IsTotallyUnimodular) :
    UnitSpace (orth (null A)) :=
  of_mu (stable_null A).orth (by rw [← mu_orth (stable_null A)]; exact mu_null_le_one ha)

end UnitSpace
end GroupOptimization.TrimodularIP.Sites
