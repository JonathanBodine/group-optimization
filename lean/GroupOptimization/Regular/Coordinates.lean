import GroupOptimization.Regular.Basic

/-!
# Coordinates of an arbitrary TU representation

Paper II, Lemma 12.1. The regular matroid may be supplied by a tall TU
representation on columns, with more coordinates than the rank. First
expand every element in the given basis. A single nonsingular projection
of that basis suffices to prove integrality and TU of all the coefficients.
-/

namespace GroupOptimization.Regular

open Polyhedra Matrix
open scoped Classical

variable {p n q : ℕ} {A : Mat ℚ p n} {r : Fin n → Fin p}

/-- Passing to a linearly independent coordinate system preserves the
labelled independence of every subset. -/
theorem mul_indep (C : Mat ℚ p n) (B : Mat ℚ n q) (h : LinearIndependent ℚ B.row)
    (X : Set (Fin p)) : LinearIndepOn ℚ (C * B) X ↔ LinearIndepOn ℚ C X := by
  have inj : Function.Injective B.vecMulLinear := Matrix.vecMul_injective_iff.mpr h
  exact ⟨fun hl ↦ LinearIndependent.of_comp B.vecMulLinear hl,
    fun hl ↦ hl.linearIndependent.map' B.vecMulLinear (LinearMap.ker_eq_bot.mpr inj)⟩

theorem normalize_indep (hr : minor A r ≠ 0) (X : Set (Fin p)) :
    LinearIndepOn ℚ (normalize A r) X ↔ LinearIndepOn ℚ A X := by
  have h := mul_indep (normalize A r) (A.submatrix r id) (minor_ne_iff.mp hr) X
  rw [normalize_mul hr] at h
  exact h.symm

private theorem coordinates (hr : minor A r ≠ 0) (V : Mat ℚ p q)
    (he : ∀ X, LinearIndepOn ℚ A X ↔ LinearIndepOn ℚ V X) :
    ∃ C : Mat ℚ p n, C * V.submatrix r id = V ∧ C.submatrix r id = 1 ∧
      ∀ X, LinearIndepOn ℚ (normalize A r) X ↔ LinearIndepOn ℚ C X := by
  have hi : LinearIndepOn ℚ A (Set.range r) :=
    (linearIndepOn_range_iff (minor_injective hr) A).mpr (minor_ne_iff.mp hr)
  have hu := (he _).mp hi
  have hB : LinearIndependent ℚ (V.submatrix r id).row :=
    (linearIndepOn_range_iff (minor_injective hr) V).mp hu
  have hspan (i : Fin p) : V i ∈ Submodule.span ℚ (Set.range (V ∘ r)) := by
    have hm : A i ∈ Submodule.span ℚ (A '' Set.range r) :=
      mem_span_of_support hr i fun j _ ↦ Set.mem_range_self j
    change V i ∈ Submodule.span ℚ (Set.range (V.row ∘ r))
    rw [Set.range_comp]
    exact hu.mem_span_iff.mpr fun hj ↦ hi.mem_span_iff.mp hm ((he _).mpr hj)
  choose C hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hspan i)
  let F : Mat ℚ p n := C
  let B := V.submatrix r id
  have hrow (i : Fin p) : C i ᵥ* B = V i := (vecMul_eq_sum (C i) B).trans (hc i)
  have hmul : F * B = V := funext hrow
  refine ⟨F, hmul, ?_, fun X ↦ ?_⟩
  · have hcancel : Function.Injective (fun z ↦ z ᵥ* B) := vecMul_injective_iff.mpr hB
    funext j
    apply hcancel
    exact (hrow (r j)).trans (congrFun (Matrix.one_mul B) j).symm
  · rw [normalize_indep hr, he X, ← mul_indep F B hB, hmul]

/-- Project a TU representation to coordinates which are independent on the basis.
The projection is needed only to identify the coefficients with an integer TU matrix. -/
private theorem integral_coordinates (V : Mat ℤ p q) (ht : TotallyUnimodular V)
    (C : Mat ℚ p n) (hB : LinearIndependent ℚ ((V.map fun z ↦ (z : ℚ)) ∘ r))
    (hm : C * (V.map fun z ↦ (z : ℚ)).submatrix r id = V.map fun z ↦ (z : ℚ)) :
    ∃ T : Mat ℤ p n, TotallyUnimodular T ∧ (T.map fun z ↦ (z : ℚ)) = C := by
  let W := (V.submatrix r id).transpose.map fun z ↦ (z : ℚ)
  obtain ⟨f, hf⟩ := (BinaryMatroids.independent_iff_square W).mp hB
  let B := V.submatrix r f
  let U := V.submatrix id f
  have hdet : B.det ≠ 0 := by
    change ((B.transpose.map fun z ↦ (z : ℚ))).det ≠ 0 at hf
    rwa [← Int.cast_det, det_transpose, Int.cast_ne_zero] at hf
  have hu : IsUnit B.det := by
    have h := (sign_iff_abs_le _).mp ((isTotallyUnimodular_iff _).mp ht n r f)
    apply Int.isUnit_iff.mpr
    change |B.det| ≤ 1 at h
    rw [abs_le] at h
    omega
  have hwhole : TotallyUnimodular (Bᵀ.fromCols Uᵀ) :=
    by
      have eq : Bᵀ.fromCols Uᵀ = Vᵀ.submatrix f (Sum.elim r id) := by
        ext i (j | j) <;> rfl
      rw [eq]
      exact ht.transpose.submatrix _ _
  have ht' : TotallyUnimodular (U * B⁻¹) := by
    apply (transpose_isTotallyUnimodular_iff _).mp
    rw [transpose_mul, transpose_nonsing_inv]
    exact tu_basis_coordinates Bᵀ Uᵀ hwhole (by rwa [det_transpose])
  refine ⟨_, ht', ?_⟩
  let Q := B.map fun z ↦ (z : ℚ)
  have hq : Q.det ≠ 0 := by unfold Q; rwa [← Int.cast_det, Int.cast_ne_zero]
  have hc : C * Q = U.map fun z ↦ (z : ℚ) := by
    have he := congrArg (fun D : Mat ℚ p q ↦ D.submatrix id f) hm
    rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id] at he
    exact he
  have hk : ((U * B⁻¹).map fun z ↦ (z : ℚ)) * Q = U.map fun z ↦ (z : ℚ) := by
    have eq : U * B⁻¹ * B = U := by rw [Matrix.mul_assoc, nonsing_inv_mul B hu, Matrix.mul_one]
    ext i j
    have e := congrArg (fun z : ℤ ↦ (z : ℚ)) (congrFun (congrFun eq i) j)
    simpa [Matrix.mul_apply, Q] using e
  have cancel (D : Mat ℚ p n) : D * Q * Q⁻¹ = D := by
    rw [Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq), Matrix.mul_one]
  exact (cancel _).symm.trans ((congrArg (· * Q⁻¹) (hk.trans hc.symm)).trans (cancel _))

/-- Normalize an arbitrary TU representation on exactly the selected row basis. -/
theorem RegularRows.coordinates (hA : RegularRows A) (hr : minor A r ≠ 0) :
    ∃ T : Mat ℤ p n, TotallyUnimodular T ∧ T.submatrix r id = 1 ∧
      ∀ X, LinearIndepOn ℚ (normalize A r) X ↔
        LinearIndepOn ℚ (T.map fun z ↦ (z : ℚ)) X := by
  obtain ⟨N, he, ha, q, W, ht, hw⟩ := (regularRows_iff _).mp hA
  let V := Wᵀ.map (fun z ↦ (z : ℚ))
  have hrep (X : Set (Fin p)) : LinearIndepOn ℚ A X ↔ LinearIndepOn ℚ V X := by
    have hX : X ⊆ N.E := he ▸ Set.subset_univ _
    exact (ha X hX).symm.trans (hw X hX)
  have hB : LinearIndependent ℚ (V ∘ r) := by
    rw [← linearIndepOn_range_iff (minor_injective hr) V, ← hrep]
    exact (linearIndepOn_range_iff (minor_injective hr) A).mpr (minor_ne_iff.mp hr)
  obtain ⟨C, hm, hb, hC⟩ := GroupOptimization.Regular.coordinates hr V hrep
  obtain ⟨T, hT, hcast⟩ := integral_coordinates Wᵀ ht.transpose C hB hm
  refine ⟨T, hT, ?_, fun X ↦ by rw [hcast]; exact hC X⟩
  rw [← hcast, submatrix_map] at hb
  ext i j
  have h := congrFun (congrFun hb i) j
  by_cases heq : i = j <;> simp [Matrix.one_apply, heq] at h ⊢ <;> exact h

end GroupOptimization.Regular
