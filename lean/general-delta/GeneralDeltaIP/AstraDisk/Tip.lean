import GeneralDeltaIP.AstraDisk.Shrink

/-! # Radial extensions meet only their own shrunken endpoints -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Metric
open scoped Classical OnePoint

namespace Village

variable {x y z w : Sphere} {A B C D U W : Set Sphere} {p q : Plane} {r : ℝ}

lemma tip_norm (h : p ∈ Rim) (l : 1/2 ≤ r) : ‖r • p‖ = r := by
  have k : ‖p‖ = 1 := by simpa [mem_sphere] using h
  rw [norm_smul,Real.norm_eq_abs,k,mul_one,abs_of_nonneg (by linarith)]

lemma shrink_disk (m : x ∈ closure south) :
    ∃ p : Plane, shrink x = (p : Sphere) ∧ ‖p‖ ≤ 1/2 := by
  rw [closure_south] at m
  obtain ⟨p,k,rfl⟩ := m
  have l : ‖p‖ ≤ 1 := by simpa [mem_closedBall] using k
  exact ⟨_,shrink_apply _,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]; linarith⟩

lemma shrink_south (m : x ∈ closure south) : shrink x ∈ south := by
  obtain ⟨p,r,l⟩ := shrink_disk m
  exact ⟨_,by simpa [mem_ball] using (show ‖p‖ < 1 by linarith),r.symm⟩

lemma stub_south (m : x ∈ equator) (l : z ∈ stub x) (ne : z ≠ x) : z ∈ south := by
  obtain ⟨p,t,rfl,lo,hi,rfl⟩ := l
  have lt : t < 1 := hi.lt_of_ne (by rintro rfl; simp at ne)
  refine ⟨_,?_,rfl⟩
  simpa [mem_ball,tip_norm (OnePoint.coe_injective.mem_set_image.mp m) lo] using lt

lemma stub_hits (m : x ∈ equator) (v : y ∈ closure south) (l : shrink y ∈ stub x) : y = x := by
  obtain ⟨p,t,rfl,lo,hi,e⟩ := l
  obtain ⟨q,r,k⟩ := shrink_disk v
  rw [OnePoint.coe_injective (r.symm.trans e),
    tip_norm (OnePoint.coe_injective.mem_set_image.mp m) lo] at k
  exact shrink.injective (by rw [e,le_antisymm k lo,shrink_apply])

lemma stub_disjoint (m : x ∈ equator) (n : y ∈ equator)
    (l : z ∈ stub x) (r : z ∈ stub y) : x = y := by
  obtain ⟨p,t,rfl,lo,_,rfl⟩ := l
  obtain ⟨q,u,rfl,k,_,e⟩ := r
  have eq := OnePoint.coe_injective e
  have same := congrArg norm eq
  rw [tip_norm (OnePoint.coe_injective.mem_set_image.mp m) lo,
    tip_norm (OnePoint.coe_injective.mem_set_image.mp n) k] at same
  subst u
  have ne : t ≠ 0 := by linarith
  apply congrArg OnePoint.some
  simpa only [inv_smul_smul₀ ne] using congrArg (fun x : Plane ↦ t⁻¹ • x) eq

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
