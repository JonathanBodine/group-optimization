import Challenges.GroupConstrainedIP.MatrixPromises
import GroupOptimization.Matroid.BinaryRegular

/-!
# Row matroids, coordinates and maximal minors

Paper II, Theorem 1.6 and Lemma 12.1. The matroid uses exactly the row labels, even
when rows coincide. Its TU representation in BinaryMatroids may have redundant coordinates.
All spans, ranks, and basis changes in this development are over the rationals.
-/

namespace GroupOptimization.Regular

open Polyhedra Matrix
open scoped Classical

variable {p n : ℕ}

/-- The representation by a TU matrix has the same independent sets as
the column matroid of the transpose. -/
theorem regularRows_iff (A : Mat ℚ p n) : RegularRows A ↔
    ∃ N : Matroid (Fin p), N.E = Set.univ ∧ BinaryMatroids.Represents Aᵀ N ∧ BinaryMatroids.Regular N := by
  constructor
  · rintro ⟨q,W,ht,hw⟩
    obtain ⟨N, ⟨he, hm⟩, _⟩ := BinaryMatroids.exists_column_matroid Aᵀ Set.univ
    exact ⟨N, he, hm, q, Wᵀ, ht.transpose, fun X hX ↦ (hm X hX).trans (hw X)⟩
  · rintro ⟨N, he, hm, q, V, ht, hv⟩
    refine ⟨q, Vᵀ, ht.transpose, fun X ↦ ?_⟩
    have hX : X ⊆ N.E := he ▸ Set.subset_univ _
    exact (hm X hX).symm.trans (hv X hX)

/-- Ordered maximal row minors. A repeated index gives zero. -/
def minor (A : Mat ℚ p n) (r : Fin n → Fin p) : ℚ :=
  (A.submatrix r id).det

/-- Common coordinate system for the columns of the normalized matrix. -/
noncomputable def normalize (A : Mat ℚ p n) (r : Fin n → Fin p) : Mat ℚ p n :=
  A * (A.submatrix r id)⁻¹

/-- Count only distinct absolute values, and omit zero. -/
noncomputable def magnitudes (A : Mat ℚ p n) : Finset ℚ :=
  (Finset.univ.image (fun r ↦ |minor A r|)).erase 0

/-- Keep precisely those entries whose absolute value equals one. -/
def unitPart (M : Mat ℚ p n) : Mat ℚ p n :=
  fun i j ↦ if |M i j| = 1 then M i j else 0

/-- A rational matrix admitting row and column scalings of a signed TU matrix.
Positive scales force the signs to agree at every entry. -/
def Scalable (M : Mat ℚ p n) : Prop :=
  ∃ (T : Mat ℤ p n) (u : Vec ℚ p) (t : Vec ℚ n),
    TotallyUnimodular T ∧ (∀ i, 0 < u i) ∧ (∀ j, 0 < t j) ∧
    ∀ i j, M i j = u i / t j * T i j

theorem minor_ne_iff {A : Mat ℚ p n} {r : Fin n → Fin p} :
    minor A r ≠ 0 ↔ LinearIndependent ℚ (A ∘ r) := by
  rw [minor, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit]
  rfl

theorem minor_injective {A : Mat ℚ p n} {r : Fin n → Fin p} (hr : minor A r ≠ 0) :
    Function.Injective r := Function.Injective.of_comp (minor_ne_iff.mp hr).injective

theorem normalize_rows {A : Mat ℚ p n} {r : Fin n → Fin p} (hr : minor A r ≠ 0) :
    (normalize A r).submatrix r id = 1 := by
  unfold normalize
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
  exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr)

theorem normalize_mul {A : Mat ℚ p n} {r : Fin n → Fin p} (hr : minor A r ≠ 0) :
    normalize A r * A.submatrix r id = A := by
  rw [normalize, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr), Matrix.mul_one]

theorem minor_normalize_mul {A : Mat ℚ p n} {r : Fin n → Fin p} (hr : minor A r ≠ 0)
    (s : Fin n → Fin p) :
    minor (normalize A r) s * minor A r = minor A s := by
  conv_rhs => rw [← normalize_mul hr]
  rw [minor, minor, minor, ← det_mul, submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_id_id]

theorem row_expansion {A : Mat ℚ p n} {r : Fin n → Fin p} (hr : minor A r ≠ 0)
    (i : Fin p) : A i = ∑ j, normalize A r i j • A (r j) := by
  have h := congrFun (normalize_mul hr) i
  rw [← h]
  exact Matrix.vecMul_eq_sum (normalize A r i) (A.submatrix r id)

theorem minor_update {A : Mat ℚ p n} {r : Fin n → Fin p} (hr : minor A r ≠ 0)
    (i : Fin p) (j : Fin n) :
    minor A (Function.update r j i) = normalize A r i j * minor A r := by
  have e : A.submatrix (Function.update r j i) id = (A.submatrix r id).updateRow j (A i) := by
    ext a b
    by_cases h : a = j <;> simp [h]
  rw [minor, e, row_expansion hr i]
  exact Matrix.det_updateRow_sum (A.submatrix r id) j (normalize A r i)

/-- Restrict a row expansion to all its nonzero coordinates. -/
theorem mem_span_of_support {A : Mat ℚ p n} {r : Fin n → Fin p} (hr : minor A r ≠ 0)
    (i : Fin p) {D : Set (Fin p)} (h : ∀ j, normalize A r i j ≠ 0 → r j ∈ D) :
    A i ∈ Submodule.span ℚ (A '' D) := by
  rw [row_expansion hr i]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : normalize A r i j = 0
  · simp [hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ (h j hj)))

end GroupOptimization.Regular
