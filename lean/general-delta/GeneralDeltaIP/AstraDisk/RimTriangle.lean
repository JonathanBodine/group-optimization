import GeneralDeltaIP.AstraDisk.AttachTriangle

/-! # A triangle attached outside along a boundary segment -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

lemma sideZero (m : d ∈ seg x y) : det (y-x) (d-x) = 0 := by
  rw [seg,segment_eq_image_lineMap] at m
  obtain ⟨t,_,rfl⟩ := m
  rw [AffineMap.lineMap_apply_module',add_sub_cancel_right]
  simp

lemma baseMeet (ne : det (y-x) (z-x) ≠ 0) (hd : d ∈ seg x y) :
    seg z d ∩ seg x y ⊆ {d} := by
  rintro w ⟨hm,h⟩
  obtain ⟨t,ht,eq⟩ := segmentVector (y := x) hm
  have hz := sideZero h
  rw [eq,det_add_right,det_smul_right,det_smul_right,sideZero hd,mul_zero,add_zero] at hz
  have et := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right ne)
  rw [← et] at eq
  simpa using eq

lemma startConnected (z d : Plane) : IsPreconnected (seg z d \ {d}) := by
  by_cases e : z = d
  · simp [e,seg,isPreconnected_empty]
  have eq : seg z d \ {d} = AffineMap.lineMap z d '' Ico (0 : ℝ) 1 := by
    rw [seg,segment_eq_image_lineMap]
    ext p
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,n⟩
      exact ⟨t,⟨ht.1,ht.2.lt_of_ne (by rintro rfl; simp at n)⟩,rfl⟩
    rintro ⟨t,ht,rfl⟩
    refine ⟨⟨t,⟨ht.1,ht.2.le⟩,rfl⟩,?_⟩
    intro m
    exact ht.2.ne (AffineMap.lineMap_injective ℝ e ((mem_singleton_iff.mp m).trans
      (AffineMap.lineMap_apply_one ..).symm))
  rw [eq]
  exact isPreconnected_Ico.image _ (by fun_prop)

lemma tri.clear (h : PDomain U) (ne : det (y-x) (z-x) ≠ 0) (hz : z ∉ shade U)
    (touch : tri x y z ∩ lip U ⊆ seg x y) :
    tri x y z ∩ shade U ⊆ seg x y := by
  rintro w ⟨m,inside⟩
  by_contra no
  have un : tri x y z = ⋃ d ∈ seg x y, seg z d :=
    (tri.cycle.trans tri.cycle).trans tri.cover
  obtain ⟨p,hp,mw⟩ := mem_iUnion₂.mp (un.le m)
  have avoid : OnePoint.some '' (seg z p \ {p}) ⊆ (frontier U)ᶜ := by
    rintro _ ⟨u,⟨hu,off⟩,rfl⟩ hu'
    have mu := un.ge (mem_iUnion₂.mpr ⟨p,hp,hu⟩)
    exact off (baseMeet ne hp ⟨hu,touch ⟨mu,hu'⟩⟩)
  rcases h.outside.determine ((startConnected z p).image _ OnePoint.continuous_coe.continuousOn)
    avoid with side|side
  · have nz : z ≠ p := by
      intro e
      subst p
      exact ne (sideZero hp)
    exact hz (subset_closure (side ⟨z,⟨left_mem_segment ..,nz⟩,rfl⟩))
  exact side ⟨w,⟨mw,fun e ↦ no ((mem_singleton_iff.mp e).symm ▸ hp)⟩,rfl⟩ inside

end GroupOptimization.GeneralDeltaIP.Astra.Disk
