import GeneralDeltaIP.AstraDisk.Sight

/-! # The spherical side away from infinity lies in every convex container -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

open scoped OnePoint

lemma compactFinite (ho : IsClosed U) (off : ∞ ∉ U) :
    IsCompact (finitePart U) ∧ OnePoint.some '' finitePart U = U := by
  have eq : OnePoint.some '' finitePart U = U := by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact (off hp).elim
    | coe x => exact ⟨x,hp,rfl⟩
  exact ⟨(OnePoint.isClosed_image_coe.mp (by rw [eq]; exact ho)).2,eq⟩

lemma ray_out (h : Convex ℝ A) (hx : x ∈ A) (hz : z ∉ A) (ht : 1 ≤ t) :
    x + t • (z-x) ∉ A := by
  intro m
  have pos := zero_lt_one.trans_le ht
  have le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hit := h hx m (sub_nonneg.mpr le) (inv_pos.mpr pos).le (by ring)
  rw [smul_add,inv_smul_smul₀ pos.ne',sub_smul,one_smul] at hit
  apply hz
  convert hit using 1
  abel

lemma convexContains (h : Convex ℝ A) (sub : C ⊆ A) (x : Plane) (hx : x ∈ A)
    (j : Jordan (OnePoint.some '' C)) (u : Region (OnePoint.some '' C)ᶜ U) (off : ∞ ∉ U) :
    closure U ⊆ OnePoint.some '' A := by
  obtain ⟨ck,eq⟩ := compactFinite (isClosed_closure (s := U))
    (by rw [j.closure u]; exact not_or.mpr ⟨off,OnePoint.infty_notMem_image_coe⟩)
  rw [← eq]
  apply image_mono
  intro z hz
  by_contra bad
  have m : (z : Sphere) ∈ closure U := hz
  rw [j.closure u] at m
  have zu := m.resolve_right (fun h ↦ bad (sub (OnePoint.coe_injective.mem_set_image.mp h)))
  let f := fun t : ℝ ↦ x + t • (z-x)
  have cont : Continuous f := by unfold f; fun_prop
  have inc : f '' Ici 1 ⊆ finitePart U := by
    apply image_subset_iff.mp
    apply u.include (((isConnected_Ici (a := (1 : ℝ))).image _ cont.continuousOn).image _
      OnePoint.continuous_coe.continuousOn)
    · rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩ h'
      exact ray_out h hx bad ht (sub (OnePoint.coe_injective.mem_set_image.mp h'))
    exact ⟨_,zu,z,⟨1,self_mem_Ici,by simp [f]⟩,rfl⟩
  obtain ⟨r,ball⟩ := ck.isBounded.subset_closedBall x
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (show z ≠ x from fun e ↦ bad (e.symm ▸ hx)))
  obtain ⟨t,ht⟩ := exists_gt (max 1 (r / ‖z-x‖))
  obtain ⟨one,lt⟩ := max_lt_iff.mp ht
  have le := mem_closedBall.mp (ball (preimage_mono subset_closure (inc (mem_image_of_mem f (show t ∈ Ici 1 from one.le)))))
  rw [dist_eq_norm,show f t - x = t • (z-x) by unfold f; abel, norm_smul,
    Real.norm_of_nonneg (zero_le_one.trans one.le)] at le
  exact (div_lt_iff₀ pos |>.mp lt).not_ge le

lemma convexDisk (h : Convex ℝ A) (sub : C ⊆ A) (x : Plane) (hx : x ∈ A)
    (j : Jordan (OnePoint.some '' C)) :
    ∃ U, Region (OnePoint.some '' C)ᶜ U ∧ closure U ⊆ OnePoint.some '' A := by
  obtain ⟨U,V,s⟩ := j.partition
  by_cases off : ∞ ∉ U
  · exact ⟨U,s.region,convexContains h sub x hx j s.region off⟩
  exact ⟨V,s.symm.region,convexContains h sub x hx j s.symm.region
    (Set.disjoint_left.mp s.apart (not_not.mp off))⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
