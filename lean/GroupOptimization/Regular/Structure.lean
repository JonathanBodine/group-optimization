import GroupOptimization.Regular.Compatibility
import GroupOptimization.Regular.Scaled

/-!
# A TU matrix and a perturbation of bounded rank

Paper II, Theorem 1.6. The structural statement is independent of recognition
and running times. The mathematical equivalence in Lemma 12.1 is proved here
as well. The input contains no scaling, representation, or elimination order.
-/

namespace GroupOptimization.Regular

open Polyhedra Matrix Finset
open scoped Classical

variable {p n : ℕ} {A M : Mat ℚ p n} {r : Fin n → Fin p}

private theorem row_smul (M : Mat ℚ p n) (u : Vec ℚ p) (hu : ∀ i, 0 < u i)
    (X : Set (Fin p)) : LinearIndepOn ℚ (fun i ↦ u i • M i) X ↔ LinearIndepOn ℚ M X := by
  let w : X → ℚˣ := fun i ↦ Units.mk0 (u i) (hu i).ne'
  constructor
  · intro h
    have h' : LinearIndependent ℚ (w • fun i : X ↦ M i) := h
    change LinearIndependent ℚ (fun i : X ↦ M i)
    simpa only [inv_smul_smul] using h'.units_smul w⁻¹
  · intro h
    exact h.linearIndependent.units_smul w

/-- Diagonal scaling of a TU matrix suffices for regularity. -/
theorem Scalable.regular (h : Scalable M) : RegularRows M := by
  apply (regularRows_iff _).mpr
  obtain ⟨T, u, t, ht, hu, hv, he⟩ := h
  let W := T.map fun z ↦ (z : ℚ)
  let D := diagonal t
  have hD : LinearIndependent ℚ D.row :=
    linearIndependent_rows_of_det_ne_zero (by
      rw [show D = diagonal t from rfl, det_diagonal]
      exact prod_ne_zero_iff.mpr fun j _ ↦ (hv j).ne')
  have hmul : M * D = Matrix.of fun i ↦ u i • W i := by
    ext i j
    change (M * diagonal t) i j = u i * (T i j : ℚ)
    rw [mul_diagonal, he, mul_right_comm, div_mul_cancel₀ _ (hv j).ne']
  obtain ⟨N, ⟨hE, hN⟩, _⟩ := BinaryMatroids.exists_column_matroid Wᵀ Set.univ
  refine ⟨N, hE, ?_, n, Tᵀ, ht.transpose, hN⟩
  intro X hX
  change N.Indep X ↔ LinearIndepOn ℚ M X
  rw [← mul_indep M D hD, hmul]
  exact (hN X hX).trans (row_smul W u hu X).symm

/-- Lemma 12.1, equivalence for every given basis. The procedure for
recognition, including its arithmetic complexity, is a separate assertion. -/
theorem scaling_test (hr : minor A r ≠ 0) : RegularRows A ↔ Scalable (normalize A r) := by
  refine ⟨fun h ↦ h.scalable hr, fun h ↦ ?_⟩
  obtain ⟨N, hE, hM, hN⟩ := (regularRows_iff _).mp h.regular
  apply (regularRows_iff _).mpr
  exact ⟨N, hE, fun X hx ↦ (hM X hx).trans (normalize_indep hr X), hN⟩

/-- Distinct positive magnitudes of maximal minors of an integer matrix. -/
def integerMagnitudes (A : Mat ℤ p n) : Finset ℕ :=
  (univ.image (fun r : Fin n → Fin p ↦ (A.submatrix r id).det.natAbs)).erase 0

theorem integer_count (B : Mat ℤ p n) :
    (magnitudes (B.map fun z ↦ (z : ℚ))).card = (integerMagnitudes B).card := by
  have eq : magnitudes (B.map fun z ↦ (z : ℚ)) =
      (integerMagnitudes B).image (fun d : ℕ ↦ (d : ℚ)) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hne, h⟩ := mem_erase.mp hd
      obtain ⟨r, _, rfl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨(B.submatrix r id).det.natAbs, mem_erase.mpr ⟨?_,
        mem_image.mpr ⟨r, mem_univ _, rfl⟩⟩, ?_⟩
      · simpa [minor, submatrix_map, ← Int.cast_det] using hne
      · rw [minor, submatrix_map, ← Int.cast_det, ← Int.cast_abs]
        rw [← Int.natCast_natAbs, Int.cast_natCast]
    · intro hd
      obtain ⟨d, hD, rfl⟩ := mem_image.mp hd
      obtain ⟨hne, h⟩ := mem_erase.mp hD
      obtain ⟨r, _, rfl⟩ := mem_image.mp h
      refine mem_erase.mpr ⟨Nat.cast_ne_zero.mpr hne, mem_image.mpr ⟨r, mem_univ _, ?_⟩⟩
      rw [minor, submatrix_map, ← Int.cast_det, ← Int.cast_abs]
      rw [← Int.natCast_natAbs, Int.cast_natCast]
  rw [eq, card_image_of_injective _ Nat.cast_injective]

end GroupOptimization.Regular
