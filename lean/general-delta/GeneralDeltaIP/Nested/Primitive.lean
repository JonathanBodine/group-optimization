import GeneralDeltaIP.Kernels.Primitive
import GeneralDeltaIP.Saturation.Basis

/-! # Every integral lattice basis has content one

A primitive presentation has rows in the lattice, so it factors through
the prescribed basis over the integers. Every common divisor of the
basis minors therefore divides the primitive content.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Intersection

open Matrix Module Saturation Submodule Cap

variable {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)} {k : ℕ}

noncomputable def rows (b : Basis (Fin k) ℤ (integralPoints L)) : Matrix (Fin k) ι ℤ :=
  Matrix.of fun i j => (b i).val j

theorem presents_rows (b : Basis (Fin k) ℤ (integralPoints L)) : Presents (rows b) L := by
  have h : ((rows b).map (Int.castRingHom ℚ)).row = L.subtype ∘ rationalBasis b := by
    funext i j
    rw [Function.comp_apply, rationalBasis_apply]
    rfl
  constructor
  · rw [h]
    exact (rationalBasis b).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr L.subtype_injective)
  · rw [rowSpace, h, Set.range_comp, ← map_span, Basis.span_eq, map_subtype_top]

omit [Fintype ι] in
private theorem factor_rows (b : Basis (Fin k) ℤ (integralPoints L)) {A : Matrix (Fin k) ι ℤ}
    (ha : Presents A L) : ∃ C : Matrix (Fin k) (Fin k) ℤ, A = C * rows b := by
  have hm (i : Fin k) : A.row i ∈ integralPoints L := by
    rw [← ha.2]
    exact subset_span ⟨i, rfl⟩
  let u : Fin k → integralPoints L := fun i => ⟨A.row i, hm i⟩
  let C : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => b.repr (u i) j
  refine ⟨C, ?_⟩
  ext i j
  have he := congrArg (integralPoints L).subtype (b.sum_repr (u i))
  rw [map_sum] at he
  simpa [Matrix.mul_apply, C, rows, Finset.sum_apply, u] using (congrFun he j).symm

theorem primitive_rows (b : Basis (Fin k) ℤ (integralPoints L)) : content (rows b) = 1 := by
  have ex := exists_primitive_presentation L
  rw [(presents_rows b).dim] at ex
  obtain ⟨A, ha, hc⟩ := ex
  obtain ⟨C, rfl⟩ := factor_rows b ha
  apply Nat.eq_one_of_dvd_one
  rw [← hc]
  apply Finset.dvd_gcd
  intro I _
  rw [magnitude, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id, det_mul,
    Int.natAbs_mul]
  exact dvd_mul_of_dvd_right (content_dvd (rows b) I) _

end GroupOptimization.GeneralDeltaIP.Intersection
