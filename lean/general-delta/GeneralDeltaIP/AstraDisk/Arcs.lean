import GeneralDeltaIP.AstraDisk.Jordan

/-! # Embedded arcs and the circles formed by gluing their endpoints -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


variable {x y : Sphere} {A B C : Set Sphere}

lemma Arc.ends (h : Arc x y A) : {x,y} ⊆ A := by
  obtain ⟨f, -, -, rfl, rfl, rfl⟩ := h
  exact insert_subset (mem_range_self _) (singleton_subset_iff.mpr (mem_range_self _))

lemma Arc.closed (h : Arc x y A) : IsClosed A := by
  obtain ⟨f, hf, -, -, -, rfl⟩ := h
  exact (isCompact_range hf).isClosed

lemma Arc.middle (h : Arc x y A) : (A \ {x,y}).Nonempty := by
  obtain ⟨f, _, hi, rfl, rfl, rfl⟩ := h
  let t : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
  refine ⟨f t, mem_range_self _, ?_⟩
  have h₀ : t ≠ 0 := by intro he; have := congrArg Subtype.val he; norm_num [t] at this
  have h₁ : t ≠ 1 := by intro he; have := congrArg Subtype.val he; norm_num [t] at this
  simp only [mem_insert_iff, mem_singleton_iff, hi.eq_iff]
  exact not_or.mpr ⟨h₀,h₁⟩

lemma Arc.in_chart {S : Set Plane} (i : C ≃ₜ S) (h : Arc x y A) (hs : A ⊆ C)
    (hx : x ∈ C) (hy : y ∈ C) :
    Schoenflies.IsArcBetween ((fun u : C ↦ (i u).val) '' (Subtype.val ⁻¹' A))
      (i ⟨x,hx⟩).val (i ⟨y,hy⟩).val := by
  obtain ⟨f,hf,hi,rfl,rfl,rfl⟩ := h
  let g : unitInterval → C := fun t ↦ ⟨f t, hs (mem_range_self _)⟩
  let j := fun u : C ↦ (i u).val
  have hj : Function.Injective j := Subtype.val_injective.comp i.injective
  let p : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have hp : ∀ t : unitInterval, p t.val = t := fun t ↦ Set.projIcc_val _ t
  refine ⟨j ∘ g ∘ p, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous g := hf.subtype_mk _
    exact (continuous_subtype_val.comp (i.continuous.comp
      (hc.comp continuous_projIcc))).continuousOn
  · intro a ha b hb hab
    have h' := hi (congrArg Subtype.val (hj hab))
    change p a = p b at h'
    rw [show p a = ⟨a,ha⟩ from hp ⟨a,ha⟩, show p b = ⟨b,hb⟩ from hp ⟨b,hb⟩] at h'
    exact congrArg Subtype.val h'
  · apply Subset.antisymm
    · rintro _ ⟨a,_,rfl⟩
      exact ⟨g (p a), mem_range_self _, rfl⟩
    · rintro _ ⟨u, ⟨a,ha⟩, rfl⟩
      refine ⟨a.val, a.property, ?_⟩
      simp only [Function.comp_apply, hp]
      exact congrArg j (Subtype.ext ha)
  · exact congrArg (j ∘ g) (hp 0)
  · exact congrArg (j ∘ g) (hp 1)


lemma Arc.join (hA : Arc x y A) (hB : Arc x y B) (hm : A ∩ B = {x,y})
    (hp : ∃ p, p ∉ A ∪ B) : Jordan (A ∪ B) := by
  obtain ⟨S,_,i,_⟩ := planeChart hp
  have hx : x ∈ A ∪ B := Or.inl (hA.ends (by simp))
  have hy : y ∈ A ∪ B := Or.inl (hA.ends (by simp))
  let j := fun u : ↥(A ∪ B) ↦ (i u).val
  have hj : Function.Injective j := Subtype.val_injective.comp i.injective
  have ha := hA.in_chart i subset_union_left hx hy
  have hb := hB.in_chart i subset_union_right hx hy
  have hJ := Schoenflies.IsJordanCurve.of_two_arcs ha hb.reverse (by
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
    have huv : v = u := hj e
    subst v
    have hmem : u.val ∈ A ∩ B := ⟨hu,hv⟩
    rw [hm, mem_insert_iff, mem_singleton_iff] at hmem
    exact hmem.imp (fun h ↦ congrArg j (Subtype.ext h)) (fun h ↦ congrArg j (Subtype.ext h)))
  rw [← image_union, ← preimage_union, Subtype.coe_preimage_self, image_univ] at hJ
  have hjS : range j = S := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact (i a).property
    · intro hz
      exact ⟨i.symm ⟨z,hz⟩, congrArg Subtype.val (i.apply_symm_apply _)⟩
  have hS : Schoenflies.IsJordanCurve S := hjS ▸ hJ
  exact ⟨i.trans (hS.homeomorph (planeJordan (Homeomorph.refl _))).some⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
