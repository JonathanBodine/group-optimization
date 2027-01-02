import TrimodularIP.Toolkit.Coordinates
import TrimodularIP.Sites.Cancellation

/-! # Every nonsingular coordinate minor has an integral inverse -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Circuits Representatives Sites Matrix Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {B S U : Set ι} {x y : ι → ℝ} {q r : ι → ℤ} {a b i j : ι}

variable (H : CoordBasis V B) {m : ℕ} {f : Fin m → ι} {g : Fin m → B}

def partialSum (H : CoordBasis V B) (g : Fin m → B) (u : Fin m → ℝ) :=
  (realMat (coord H)).submatrix id g *ᵥ u

theorem partial_mem (g : Fin m → B) (u : Fin m → ℝ) : partialSum H g u ∈ V := by
  have hs : columns ((coord H).submatrix id g) ≤ V := by
    rw [columns,range_mulVecLin,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact (coord_spec H (g j)).1.elementary.mem
  exact hs ⟨u,rfl⟩

theorem partial_at (hg : Injective g) (u : Fin m → ℝ) (a : Fin m) :
    partialSum H g u (g a).val = u a := by
  simp [partialSum,mulVec,dotProduct,realMat,identity H,hg.eq_iff]

theorem partial_off (u : Fin m → ℝ) {a : B} (ha : a ∉ Set.range g) :
    partialSum H g u a.val = 0 := by
  have hn (b : Fin m) : a ≠ g b := fun h ↦ ha ⟨b,h.symm⟩
  simp [partialSum,mulVec,dotProduct,realMat,identity H,hn]

def fixedRows (f : Fin m → ι) (g : Fin m → B) :=
  Set.range f ∪ (Subtype.val '' (Set.range g)ᶜ)

theorem separates_fixed (hg : Injective g)
    (hn : IsUnit ((realMat (coord H)).submatrix f g)) :
    Separates V (fixedRows f g) := by
  intro z hz he
  let u := fun j ↦ z (g j).val
  have eq : partialSum H g u = z := by
    apply H.sep.ext (partial_mem H g u) hz
    intro i hi
    let a : B := ⟨i,hi⟩
    change partialSum H g u a.val = z a.val
    by_cases h : a ∈ Set.range g
    · obtain ⟨j,hj⟩ := h
      rw [← hj]
      exact partial_at H hg u j
    exact (partial_off H u h).trans (he _ (.inr ⟨a,h,rfl⟩)).symm
  have hu : u = 0 := by
    apply mulVec_injective_of_isUnit hn
    rw [mulVec_zero]
    ext j
    change partialSum H g u (f j) = 0
    rw [eq]
    exact he _ (.inl ⟨j,rfl⟩)
  rw [← eq,hu,partialSum,mulVec_zero]

theorem integral_inverse (hv : UnitSpace V) (hg : Injective g)
    (hn : IsUnit ((realMat (coord H)).submatrix f g)) (w : Fin m → ℤ) :
    ∃ z : Fin m → ℤ, ((coord H).submatrix f g) *ᵥ z = w := by
  let M := (realMat (coord H)).submatrix f g
  let u := M⁻¹ *ᵥ realVec w
  have hu : M *ᵥ u = realVec w := by
    unfold u
    rw [mulVec_mulVec,mul_nonsing_inv M
      ((isUnit_iff_isUnit_det M).mp hn),one_mulVec]
  have hi : ∀ i ∈ fixedRows f g, ∃ t : ℤ, partialSum H g u i = t := by
    rintro _ (⟨j,rfl⟩ | ⟨a,ha,rfl⟩)
    · exact ⟨w j,congrFun hu j⟩
    · exact ⟨0,by rw [partial_off H u (show a ∉ Set.range g from ha),Int.cast_zero]⟩
  obtain ⟨q,hq⟩ := integral_on_separating hv (separates_fixed H hg hn) (partial_mem H g u) hi
  let z := fun j ↦ q (g j).val
  have hz : realVec z = u := funext fun j ↦ (congrFun hq (g j).val).trans (partial_at H hg u j)
  refine ⟨z,realVec_injective ?_⟩
  rw [← real_product,hz]
  exact hu


theorem coord_tu (hv : UnitSpace V) : (coord H).IsTotallyUnimodular := by
  intro m f g _ hg
  let M := (coord H).submatrix f g
  by_cases he : M.det = 0
  · exact ⟨0,he.symm⟩
  have hn : IsUnit ((realMat (coord H)).submatrix f g) := by
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    change (realMat M).det ≠ 0
    rw [show (realMat M).det = (M.det:ℝ) from (Int.cast_det M).symm]
    exact_mod_cast he
  choose z hz using fun i : Fin m ↦ integral_inverse H hv hg hn ((1 : Matrix (Fin m) (Fin m) ℤ).col i)
  let Z : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j ↦ z j i
  have hZ : M * Z = 1 := by
    ext i j
    exact congrFun (hz j) i
  have hprod : M.det * Z.det = 1 := by rw [← det_mul,hZ,det_one]
  have hu : IsUnit M.det := ⟨⟨M.det,Z.det,hprod,by rw [mul_comm,hprod]⟩,rfl⟩
  rcases Int.isUnit_iff.mp hu with e|e
  · exact ⟨1,e.symm⟩
  · exact ⟨-1,by simpa [M] using e.symm⟩

def TUKernel (V : Submodule ℝ (ι → ℝ)) :=
  ∃ (ρ : Type) (_ : Fintype ρ) (T : Matrix ρ ι ℤ), T.IsTotallyUnimodular ∧ null T = V

/-- In particular a rational space whose primitive circuits are ternary
has an actual TU equation matrix. -/
theorem equations (hv : UnitSpace V) : TUKernel V := by
  obtain ⟨B,_,hB⟩ := chooseBasis hv.dual (separates_all _)
  refine ⟨B,inferInstance,(coord hB)ᵀ,(coord_tu hB hv.dual).transpose,?_⟩
  rw [← orth_columns_eq_null,coord_range,Projection.orth_twice hv.stable]

theorem subspaces (hv : UnitSpace V) (S : Set ι) :
    TUKernel (inside V S) ∧ TUKernel (project V S) :=
  ⟨equations (unit_inside hv S),equations (unit_project hv S)⟩

end GroupOptimization.TrimodularIP.Toolkit
