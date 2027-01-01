import GeneralDeltaChallenges.Paper2ShortFlag
import GeneralDeltaIP.Paper2.PrimeProgram
import GeneralDeltaIP.Intersection.Integral
import GeneralDeltaIP.ScaledChart.Results
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.Classes

/-! # Identity charts of the two nested spaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

structure Chart (X : Submodule ℚ (Fin n → ℚ)) (h : ℕ) where
  I : Fin h → Fin n
  A : Matrix (Fin h) (Fin n) ℚ
  pivot : A.submatrix id I = 1
  span : Submodule.span ℚ (Set.range A.row) = X

namespace Chart

def ofPivot {H : Matrix (Fin h) (Fin n) ℤ} {I : Fin h → Fin n}
    (ok : OddPivot.valid H I) : Chart (Cap.rowSpace H) h where
  I := I
  A := OddPivot.chart H I
  pivot := by
    rw [OddPivot.chart,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ok)
  span := by
    simpa only [one_smul] using! Gain.chart_span (overQ H) ((overQ H).submatrix id I)
      ok (one_ne_zero : (1 : ℚ) ≠ 0)

variable (C : Chart X h)

theorem independent : LinearIndependent ℚ C.A.row := by
  apply (MinorBounds.independent_iff_square C.Aᵀ).mpr
  refine ⟨C.I,?_⟩
  rw [← transpose_submatrix,det_transpose,C.pivot,det_one]
  exact one_ne_zero

include C in
theorem dim : finrank ℚ X = h := by
  have e := finrank_span_eq_card C.independent
  rw [C.span, Fintype.card_fin] at e
  exact e

theorem row (i) : C.A i ∈ X :=
  C.span.le (Submodule.subset_span ⟨i,rfl⟩)

theorem mem (v : Fin h → ℚ) : v ᵥ* C.A ∈ X := by
  rw [vecMul_eq_sum]
  exact Submodule.sum_mem X fun j _ ↦ X.smul_mem _ (C.row j)

theorem read (v : Fin h → ℚ) : (v ᵥ* C.A) ∘ C.I = v := by
  change v ᵥ* C.A.submatrix id C.I = _
  rw [C.pivot,vecMul_one]

theorem expand {x : Fin n → ℚ} (hx : x ∈ X) : (x ∘ C.I) ᵥ* C.A = x := by
  rw [← C.span] at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    have he : C.A.row i ∘ C.I = Pi.single i 1 := by
      funext j
      change C.A.submatrix id C.I i j = _
      rw [C.pivot,Matrix.one_apply,Pi.single_apply]
      simp [eq_comm]
    rw [he, single_one_vecMul]
  | zero => exact zero_vecMul _
  | add x y _ _ h k =>
    change (x ∘ C.I + y ∘ C.I) ᵥ* C.A = _
    rw [add_vecMul,h,k]
  | smul a x _ h =>
    change (a • (x ∘ C.I)) ᵥ* C.A = _
    rw [smul_vecMul,h]

theorem recover {x y : Fin n → ℚ} (hx : x ∈ X) (hy : y ∈ X)
    (h : ∀ j, x (C.I j) = y (C.I j)) : x = y :=
  (C.expand hx).symm.trans ((congrArg (· ᵥ* C.A) (show x ∘ C.I = y ∘ C.I from
    funext h)).trans (C.expand hy))

theorem factor {H : Matrix (Fin h) (Fin n) ℤ} (h : Presents H X) :
    (overQ H).submatrix id C.I * C.A = overQ H := by
  ext i j
  have mem : (overQ H).row i ∈ X := by
    rw [← h.2]
    exact Submodule.subset_span (Set.mem_range_self i)
  exact congrFun (C.expand mem) j

theorem valid {H : Matrix (Fin h) (Fin n) ℤ} (h : Presents H X) :
    OddPivot.valid H C.I := by
  obtain ⟨J,hJ⟩ := h.exists_ne_zero
  have hQ : ((overQ H).submatrix id J).det ≠ 0 := by
    rw [magnitude,Int.natAbs_ne_zero,← Int.cast_ne_zero (α := ℚ), Int.cast_det] at hJ
    exact hJ
  have e : (overQ H).submatrix id J = (overQ H).submatrix id C.I * C.A.submatrix id J :=
    congrArg (fun M : Matrix _ _ ℚ ↦ M.submatrix id J) (C.factor h).symm
  rw [e,det_mul] at hQ
  exact left_ne_zero_of_mul hQ

theorem asChart {H : Matrix (Fin h) (Fin n) ℤ} (h : Presents H X) :
    OddPivot.chart H C.I = C.A := by
  rw [OddPivot.chart]
  conv_lhs => rhs; rw [← C.factor h]
  rw [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (C.valid h)), Matrix.one_mul]

end Chart
end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
