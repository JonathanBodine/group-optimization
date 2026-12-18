import GroupOptimization.Circuits.Content
import GroupOptimization.Matroid.BinaryRegular

/-!
# Integral column bases for rational subspaces

The word "basis" here means a real basis with integer coordinates.
Saturation of its integer span is not required.
-/

namespace GroupOptimization.Circuits

open Submodule Module Matrix

variable {ι : Type} [Fintype ι] {U : Submodule ℝ (ι → ℝ)} {r s : ℕ}

def integralVectors (U : Submodule ℝ (ι → ℝ)) : Set (ι → ℝ) :=
  {x | x ∈ U ∧ ∃ z, realVec z = x}

/-- The primitive integer generators span every stable subspace. -/
theorem Stable.integral_span (h : Stable U) : span ℝ (integralVectors U) = U := by
  refine le_antisymm (span_le.mpr fun _ hx ↦ hx.1) ?_
  intro x hx
  obtain ⟨l, hl⟩ := decomposition h hx
  rw [← hl.sum]
  apply list_sum_mem
  intro y hy
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  exact Submodule.smul_mem _ _ (subset_span ⟨(hl.terms t ht).2.1.elementary.mem, _, rfl⟩)

def Full (A : Matrix ι (Fin r) ℤ) : Prop := LinearIndependent ℝ (realMat A).col

/-- The determinants use ordered index lists. Repeated indices contribute zero. -/
def orderedDet (A : Matrix ι (Fin r) ℤ) (f : Fin r → ι) : ℤ :=
  (A.submatrix f id).det

def magn (A : Matrix ι (Fin r) ℤ) (f : Fin r → ι) : ℕ :=
  (orderedDet A f).natAbs

def height (A : Matrix ι (Fin r) ℤ) : ℕ := normalizedMax (magn A)

variable {A : Matrix ι (Fin r) ℤ} {B : Matrix ι (Fin s) ℤ}

omit [Fintype ι] in
theorem cast_orderedDet (A : Matrix ι (Fin r) ℤ) (f : Fin r → ι) :
    (orderedDet A f : ℝ) = ((realMat A).submatrix f id).det :=
  Int.cast_det _

theorem full_iff : Full A ↔ ∃ f, orderedDet A f ≠ 0 := by
  rw [Full, BinaryMatroids.independent_iff_square]
  simp_rw [← cast_orderedDet, Int.cast_ne_zero]

omit [Fintype ι] in
theorem Full.dim (ha : Full A) : finrank ℝ (columns A) = r := by
  rw [columns, range_mulVecLin, finrank_span_eq_card ha, Fintype.card_fin]

omit [Fintype ι] in
/-- A nonsingular maximal minor has no row repetitions. -/
theorem injective_of_det {f : Fin r → ι} (h : orderedDet A f ≠ 0) : Function.Injective f := by
  have hh : ((realMat A).submatrix f id).det ≠ 0 := by rw [← cast_orderedDet]; exact_mod_cast h
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit] at hh
  exact Function.Injective.of_comp (show Function.Injective ((realMat A).row ∘ f) from hh.injective)

theorem Full.nonzero (h : Full A) : ∃ f, magn A f ≠ 0 := by
  obtain ⟨f, hf⟩ := full_iff.mp h
  exact ⟨f, Int.natAbs_ne_zero.mpr hf⟩

/-- Every rational subspace admits an integral column basis, including dimension zero. -/
theorem Stable.frame (h : Stable U) :
    ∃ (r : ℕ) (A : Matrix ι (Fin r) ℤ), Full A ∧ columns A = U := by
  classical
  obtain ⟨b, hb, he, hi⟩ := exists_linearIndependent ℝ (integralVectors U)
  let := hi.finite
  let := Fintype.ofFinite b
  let e := (Fintype.equivFin b).symm
  have hz : ∀ j, ∃ z, realVec z = (e j).val := fun j ↦ (hb (e j).property).2
  choose z hh using hz
  let A : Matrix ι (Fin (Fintype.card b)) ℤ := fun i j ↦ z j i
  have hc : (realMat A).col = Subtype.val ∘ e := funext hh
  refine ⟨_, A, ?_, ?_⟩
  · rw [Full, hc]
    exact hi.comp e e.injective
  · rw [columns, range_mulVecLin, hc, e.surjective.range_comp,
      Subtype.range_val, he, h.integral_span]

omit [Fintype ι] in
/-- If B takes values in the column space of A, factor it over the reals. -/
theorem factor (h : columns B ≤ columns A) :
    ∃ M : Matrix (Fin r) (Fin s) ℝ, realMat B = realMat A * M := by
  have ex : ∀ j, ∃ v, realMat A *ᵥ v = (realMat B).col j := by
    intro j
    apply h
    rw [columns, range_mulVecLin]
    exact subset_span ⟨j, rfl⟩
  choose v hv using ex
  refine ⟨fun i j ↦ v j i, ?_⟩
  ext i j
  exact (congrFun (hv j) i).symm

end GroupOptimization.Circuits
