import GeneralDeltaIP.AstraDisk.Arcs

/-! # Local connectedness at the rim and the side away from a connected set -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


variable {C U V W A B D : Set Sphere} {x y : Sphere}

lemma Jordan.frontier (hC : Jordan C) (hu : Region Cᶜ U) : frontier U = C := (hC.disk hu).2.1

lemma Jordan.isOpen (hC : Jordan C) (hu : Region Cᶜ U) : IsOpen U :=
  (hC.other hu).choose_spec.1

lemma Jordan.outside (hC : Jordan C) (hu : Region Cᶜ U) :
    Splits Cᶜ U (closure U)ᶜ := by
  obtain ⟨V,h⟩ := hC.other hu
  rwa [h.outside (hC.frontier hu)]

lemma Jordan.closure (hC : Jordan C) (hu : Region Cᶜ U) : closure U = U ∪ C := by
  rw [← hC.frontier hu, (hC.isOpen hu).frontier_eq, union_sdiff_self]
  exact (union_eq_right.mpr subset_closure).symm

lemma Jordan.near (hC : Jordan C) (hu : Region Cᶜ U) (hx : x ∈ C)
    (ho : IsOpen W) (hw : x ∈ W) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ IsPreconnected (V ∩ U) := by
  obtain ⟨m, hm, he⟩ := hC.straighten hu
  obtain ⟨p, _, hp⟩ := show m x ∈ equator from hm ▸ mem_image_of_mem m hx
  have hop := (m.isOpenMap W ho).preimage (OnePoint.continuous_coe (X := Plane))
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hop p
    (show ↑p ∈ m '' W by rw [hp]; exact mem_image_of_mem m hw)
  let D : Set Sphere := OnePoint.some '' ball p r
  refine ⟨m ⁻¹' D, (OnePoint.isOpen_image_coe.mpr isOpen_ball).preimage m.continuous,
    ⟨p, mem_ball_self hr, hp⟩, ?_, ?_⟩
  · rintro z ⟨a, ha, hza⟩
    exact m.injective.mem_set_image.mp (hza ▸ hs ha)
  · have hv : m ⁻¹' D ∩ U = m.symm '' (D ∩ south) := by
      rw [m.symm.image_eq_preimage_symm, ← he, Homeomorph.symm_symm, preimage_inter,
        preimage_image_eq _ m.injective]
    rw [hv]
    apply IsPreconnected.image _ _ m.symm.continuous.continuousOn
    rw [show D ∩ south = OnePoint.some '' (ball p r ∩ ball (0 : Plane) 1) from
      (Set.image_inter OnePoint.coe_injective).symm]
    exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn

lemma Jordan.away (hC : Jordan C) (hA : Jordan A) (hs : Splits Cᶜ U W) (hw : W ⊆ Aᶜ) :
    ∃ V, Region Aᶜ V ∧ V ⊆ U := by
  obtain ⟨V₁,V₂,h⟩ := hA.partition
  obtain ⟨V,hV,hdis⟩ : ∃ V, Region Aᶜ V ∧ Disjoint V W := by
    rcases h.determine hs.symm.region.1.isPreconnected hw with h' | h'
    · exact ⟨V₂, h.symm.region, h.apart.symm.mono_right h'⟩
    · exact ⟨V₁, h.region, h.apart.mono_right h'⟩
  refine ⟨V,hV,?_⟩
  rw [← hs.symm.outside (hC.frontier hs.symm.region)]
  intro z hz hzc
  obtain ⟨_, h₁, h₂⟩ := mem_closure_iff.mp hzc V (hA.isOpen hV) hz
  exact disjoint_left.mp hdis h₁ h₂

/-- If two Jordan loops share an arc, then at interior points of the arc
the two distinct adjacent regions cover a punctured neighborhood together. -/
lemma localCover (hA : Jordan A) (hB : Jordan B)
    (ha : Region Aᶜ U) (hb : Region Bᶜ V) (hd : Disjoint U V)
    (hx : x ∈ A) (hy : x ∈ B) (ho : IsOpen W) (hw : x ∈ W) (he : W ∩ B ⊆ A) :
    x ∈ interior (closure U ∪ closure V) := by
  obtain ⟨L, hL⟩ := hA.other ha
  obtain ⟨N,hn,hxN,hs,hcon⟩ := hA.near hL.symm.region hx ho hw
  have ht : N ∩ L ⊆ Bᶜ := by
    rintro z ⟨hz,hzL⟩ hzB
    exact hL.symm.region.2.1 hzL (he ⟨hs hz,hzB⟩)
  have hvx : x ∈ closure V := by rw [hB.closure hb]; exact Or.inr hy
  obtain ⟨z,hzN,hzV⟩ := mem_closure_iff.mp hvx N hn hxN
  have hzL : z ∈ L := by
    rw [← hL.outside (hA.frontier ha)]
    intro hz
    obtain ⟨w,hwV,hwU⟩ := mem_closure_iff.mp hz V (hB.isOpen hb) hzV
    exact disjoint_left.mp hd hwU hwV
  have hv := hb.include (W := N ∩ L) ⟨⟨z,hzN,hzL⟩,hcon⟩ ht ⟨z,hzV,hzN,hzL⟩
  refine interior_maximal (t := N) ?_ hn hxN
  intro z hz
  by_cases hc : z ∈ closure U
  · exact Or.inl hc
  · exact Or.inr (subset_closure (hv ⟨hz, (hL.outside (hA.frontier ha)) ▸ hc⟩))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
