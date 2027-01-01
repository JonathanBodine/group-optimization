import GeneralDeltaIP.AstraDisk.Sphere

/-! # A traversal of the Euclidean unit circle -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


open Real

def roundPoint (t : ℝ) : Rim :=
  ⟨Complex.orthonormalBasisOneI.repr (circleMap 0 1 (t * (2 * π))), by
    simp [Rim]⟩

lemma roundPoint_continuous : Continuous roundPoint := by
  unfold roundPoint circleMap
  fun_prop

lemma roundPoint_close : roundPoint 0 = roundPoint 1 := by
  apply Subtype.ext
  simp only [roundPoint, zero_mul, one_mul]
  apply congrArg Complex.orthonormalBasisOneI.repr
  simpa only [zero_add] using ((periodic_circleMap 0 1) 0).symm

lemma roundPoint_inj : InjOn roundPoint (Ico 0 1) := by
  have hpos : 0 < 2 * π := by positivity
  have hm : MapsTo (fun t ↦ t * (2 * π)) (Ico (0 : ℝ) 1) (Ico 0 (2 * π)) :=
    fun _ ht ↦ ⟨mul_nonneg ht.1 hpos.le, mul_lt_of_lt_one_left hpos ht.2⟩
  intro x hx y hy hxy
  exact mul_right_cancel₀ hpos.ne' ((injOn_circleMap_of_abs_sub_le' one_ne_zero
    (by rw [sub_zero])) (hm hx) (hm hy)
      (Complex.orthonormalBasisOneI.repr.injective (congrArg Subtype.val hxy)))

lemma roundPoint_onto : SurjOn roundPoint unitInterval univ := by
  rintro ⟨x, hx⟩ _
  let f := Complex.orthonormalBasisOneI.repr
  let z := f.symm x
  have hz : ‖z‖ = 1 := by simpa [z, Rim, mem_sphere] using hx
  have hp : 0 < 2 * π := by positivity
  have hi := (periodic_circleMap 0 1).image_Icc hp 0
  rw [zero_add] at hi
  have hm : z ∈ circleMap 0 1 '' Icc 0 (2 * π) := by
    rw [hi]
    refine ⟨z.arg, ?_⟩
    simpa [circleMap, hz] using Complex.norm_mul_exp_arg_mul_I z
  obtain ⟨t, ht, he⟩ := hm
  refine ⟨t / (2 * π), ⟨div_nonneg ht.1 hp.le, (div_le_one hp).mpr ht.2⟩, ?_⟩
  apply Subtype.ext
  change f (circleMap 0 1 (t / (2 * π) * _)) = x
  rw [div_mul_cancel₀ _ hp.ne', he]
  exact f.apply_symm_apply x

end GroupOptimization.GeneralDeltaIP.Astra.Disk
