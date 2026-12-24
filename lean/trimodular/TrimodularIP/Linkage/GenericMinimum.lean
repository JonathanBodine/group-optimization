import TrimodularIP.Linkage.Corner

/-! # Uniqueness of a generic minimum on a cone fiber -/
noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset Sites Sites.Projection Linkage
open scoped Classical

theorem Linkage.Generic.uniqueMinimum {ι : Type} [Fintype ι] {n : ℕ}
    {D : Matrix ι (Fin n) ℤ} {I S : Finset ι} {x y : Fin n → ℝ} {c : Form n}
    (hg : Generic D c) (hx : x ∈ fiber D I S) (hy : y ∈ fiber D I S)
    (hm : ∀ z ∈ fiber D I S, c x ≤ c z) (he : c x = c y) : y = x := by
  have ho : Optimal D I c (x+y) := by
    intro z hz hk
    have hhalf : (1/2 : ℝ) • z ∈ fiber D I S := by
      refine ⟨by rw [mulVec_smul]; exact smul_nonneg (by norm_num) hz,fun i hi ↦ ?_⟩
      have ht := mem_kernel.mp hk i hi
      rw [mulVec_sub,mulVec_add,Pi.sub_apply,Pi.add_apply,hx.2 i hi,hy.2 i hi] at ht
      rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
      linarith
    have ha := hm _ hhalf
    rw [map_smul,smul_eq_mul] at ha
    rw [map_add]
    linarith
  apply sub_eq_zero.mp
  apply ho.corner hg (by rw [mulVec_add]; exact add_nonneg hx.1 hy.1)
  · exact mem_kernel.mpr fun i hi ↦ by
      rw [mulVec_sub,Pi.sub_apply,hx.2 i hi,hy.2 i hi,sub_self]
  intro i hi
  have hx' : 0 ≤ position D i x := hx.1 i
  have hy' : 0 ≤ position D i y := hy.1 i
  rw [map_add] at hi
  rw [map_sub]
  linarith

end GroupOptimization.TrimodularIP
