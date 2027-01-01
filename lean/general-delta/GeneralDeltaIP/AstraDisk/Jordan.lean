import GeneralDeltaIP.AstraDisk.Regions
import GeneralDeltaIP.AstraDisk.Round
import Schoenflies.JordanSchoenflies

/-! # The prescribed-boundary extension on either side, 8.11(1) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


variable {C U V : Set Sphere}

lemma planeJordan {S : Set Plane} (e : S ≃ₜ Rim) : Schoenflies.IsJordanCurve S := by
  refine ⟨fun t ↦ (e.symm (roundPoint t)).val, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (continuous_subtype_val.comp (e.symm.continuous.comp roundPoint_continuous)).continuousOn
  · rw [roundPoint_close]
  · intro t ht u hu htu
    exact roundPoint_inj ht hu (e.symm.injective (Subtype.ext htu))
  · apply Subset.antisymm
    · exact image_subset_iff.mpr fun _ _ ↦ (e.symm _).property
    · intro x hx
      obtain ⟨t, ht, he⟩ := roundPoint_onto (mem_univ (e ⟨x, hx⟩))
      exact ⟨t, ht, by simp only [he, e.symm_apply_apply]⟩

lemma planeChart (hp : ∃ p, p ∉ C) :
    ∃ (S : Set Plane) (f : Sphere ≃ₜ Sphere) (i : C ≃ₜ S),
      ∀ x : C, f x.val = ↑(i x).val := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨f, hf⟩ := movePole p
  let S := OnePoint.some ⁻¹' (f '' C)
  have hs : OnePoint.some '' S = f '' C := by
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← OnePoint.compl_infty]
    exact fun he ↦ hp ((f.injective (he.trans hf.symm)) ▸ hx)
  let j : S ≃ₜ ↥(f '' C) :=
    (OnePoint.isOpenEmbedding_coe.toIsEmbedding.homeomorphImage S).trans
      (Homeomorph.setCongr hs)
  refine ⟨S, f, (f.image C).trans j.symm, fun x ↦ ?_⟩
  exact congrArg Subtype.val (j.apply_symm_apply (f.image C x)).symm

lemma extendSphere (e : C ≃ₜ Rim) : ∃ m : Sphere ≃ₜ Sphere, Matches e m := by
  obtain ⟨S, f, i, hi⟩ := planeChart (Jordan.proper ⟨e⟩)
  let a := i.symm.trans e
  obtain ⟨g, hg⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    (planeJordan a) (planeJordan (Homeomorph.refl _)) a
  refine ⟨f.trans g.onePointCongr, fun x ↦ ?_⟩
  rw [Homeomorph.trans_apply, hi]
  change ↑(g (i x).val) = (_ : Sphere)
  rw [hg (i x)]
  simp [a]

lemma Jordan.straighten (hc : Jordan C) (h : Region Cᶜ U) :
    ∃ m : Sphere ≃ₜ Sphere, m '' C = equator ∧ m '' U = south := by
  obtain ⟨_, hm⟩ := extendSphere hc.some
  obtain ⟨m, hmatch, ht⟩ := hm.normalize h
  exact ⟨m, hmatch.image_eq, ht⟩

lemma Jordan.disk (hc : Jordan C) (h : Region Cᶜ U) : DiskSide C U := by
  obtain ⟨m, he, ht⟩ := hc.straighten h
  have hf : frontier U = C := m.injective.image_injective <| by
    rw [m.image_frontier, ht, frontier_south, he]
  have hr : interior (closure U) = U := m.injective.image_injective <| by
    rw [m.image_interior, m.image_closure, ht, interior_closure_south]
  refine ⟨h, hf, hr, fun e ↦ ?_⟩
  obtain ⟨_, hm⟩ := extendSphere e
  obtain ⟨f, hmatch, hside⟩ := hm.normalize h
  have hcl : f '' closure U = OnePoint.some '' UnitDisk := by
    rw [f.image_closure, hside, closure_south]
  let j := OnePoint.isOpenEmbedding_coe.toIsEmbedding.homeomorphImage UnitDisk
  let k := (f.image (closure U)).trans (Homeomorph.setCongr hcl)
  refine ⟨k.trans j.symm, fun x ↦ ?_⟩
  have hx : x.val ∈ closure U := frontier_subset_closure (hf.symm ▸ x.property)
  let y : closure U := ⟨x.val, hx⟩
  refine ⟨y, rfl, OnePoint.coe_injective ?_⟩
  exact (congrArg Subtype.val (j.apply_symm_apply (k y))).trans (hmatch x)

lemma Jordan.partition (hc : Jordan C) : ∃ U V, Splits Cᶜ U V := by
  obtain ⟨_, hm⟩ := extendSphere hc.some
  exact ⟨_, _, hm.splits⟩

theorem jordanSides : JordanSides := by
  intro C hc
  obtain ⟨U,V,h⟩ := hc.partition
  exact ⟨U, V, h, hc.disk h.region, hc.disk h.symm.region⟩

lemma Jordan.other (hc : Jordan C) (h : Region Cᶜ U) : ∃ V, Splits Cᶜ U V := by
  obtain ⟨A,B,hs⟩ := hc.partition
  rcases hs.classify h with rfl | rfl
  · exact ⟨B, hs⟩
  · exact ⟨A, hs.symm⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
