import GeneralDeltaChallenges.AstraDiskVillage
import GeneralDeltaIP.AstraDisk.Coded

/-! # Moving disk paths inside except at the four specified boundary points -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Metric
open scoped Classical OnePoint

namespace Village

variable {x y z w : Sphere} {A B C D U W : Set Sphere} {p q : Plane} {r : ℝ}

def halfScale : Plane ≃ₜ Plane where
  toFun x := (1/2 : ℝ) • x
  invFun x := (2 : ℝ) • x
  left_inv := by intro x; dsimp only; rw [smul_smul]; norm_num
  right_inv := by intro x; dsimp only; rw [smul_smul]; norm_num
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def shrink := halfScale.onePointCongr

lemma shrink_apply (p : Plane) : shrink p = ((1/2 : ℝ) • p : Plane) := rfl

def stub (x : Sphere) : Set Sphere :=
  {z | ∃ (p : Plane) (t : ℝ), (p : Sphere) = x ∧ 1/2 ≤ t ∧ t ≤ 1 ∧ z = (↑(t • p) : Sphere)}

lemma stub_arc (m : x ∈ equator) : Arc x (shrink x) (stub x) := by
  obtain ⟨p,h,rfl⟩ := m
  have k : ‖p‖ = 1 := by simpa [mem_sphere] using h
  have ne : p ≠ 0 := by intro e; simp [e] at k
  let f := fun t : unitInterval ↦ ((1-t.val/2) • p : Plane)
  refine ⟨OnePoint.some ∘ f,OnePoint.continuous_coe.comp (by unfold f; fun_prop),?_,?_,?_,?_⟩
  · intro u v eq
    have same : 1-u.val/2 = 1-v.val/2 := smul_left_injective ℝ ne (OnePoint.coe_injective eq)
    exact Subtype.ext (by linarith)
  · simp [f]
  · rw [shrink_apply]
    norm_num [f]
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨p,1-t.val/2,rfl,by linarith [t.property.2],by linarith [t.property.1],rfl⟩
  rintro ⟨q,t,e,l,r,rfl⟩
  obtain rfl := OnePoint.coe_injective e
  refine ⟨⟨2-2*t,by constructor <;> linarith⟩,?_⟩
  change (↑((1-(2-2*t)/2) • q) : Sphere) = ↑(t • q)
  rw [show (1:ℝ)-(2-2*t)/2=t by ring]

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
