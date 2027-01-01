import GeneralDeltaIP.AstraDisk.PolyCut

/-! # Cutting polygonal arcs and drawing crosscuts -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

lemma Arc.prefix {f : unitInterval → Sphere} (hf : Continuous f) (hi : Function.Injective f)
    {t : unitInterval} (ht : t ≠ 0) : Arc (f 0) (f t) (f '' Iic t) := by
  have pos : 0 < t.val := t.property.1.lt_of_ne (fun e ↦ ht (Subtype.ext e.symm))
  refine ⟨fun s ↦ f (t*s),hf.comp (continuous_const.mul continuous_id),?_,by simp,by simp,?_⟩
  · intro u v e
    exact Subtype.ext (mul_left_cancel₀ pos.ne' (congrArg Subtype.val (hi e)))
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,unitInterval.mul_le_left,rfl⟩
  rintro ⟨s,hs,rfl⟩
  refine ⟨⟨s.val / t.val,div_nonneg s.property.1 pos.le,(div_le_one pos).mpr hs⟩,?_⟩
  exact congrArg f (Subtype.ext (mul_div_cancel₀ s.val pos.ne'))

lemma Arc.split (p : Arc x y A) (hz : z ∈ A \ {x,y}) :
    ∃ B D, Arc x z B ∧ Arc y z D ∧ B ∪ D = A ∧ B ∩ D = {z} := by
  obtain ⟨f,hf,hi,rfl,rfl,rfl⟩ := p
  obtain ⟨⟨t,rfl⟩,off⟩ := hz
  have n : t ≠ 0 := fun e ↦ off (.inl (congrArg f e))
  have n' : unitInterval.symm t ≠ 0 := by
    intro e
    have et := congrArg unitInterval.symm e
    simp at et
    exact off (.inr (congrArg f et))
  have b := Arc.prefix (hf.comp unitInterval.continuous_symm)
    (hi.comp unitInterval.symmHomeomorph.injective) n'
  have eq : unitInterval.symm '' Iic (unitInterval.symm t) = Ici t := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [mem_Ici,← unitInterval.symm_le_symm,unitInterval.symm_symm]
      exact hv
    exact fun hu ↦ ⟨_,unitInterval.symm_le_symm.mpr hu,unitInterval.symm_symm _⟩
  simp only [Function.comp_apply,unitInterval.symm_zero,unitInterval.symm_symm,← image_image,eq] at b
  refine ⟨_,_,Arc.prefix hf hi n,b,?_,?_⟩
  · rw [← image_union,Iic_union_Ici,image_univ]
  rw [← image_inter hi,inter_comm,Ici_inter_Iic,Icc_self,image_singleton]

lemma PTrace.crosscut (poly : PTrace C) (j : Jordan C) (u : Region Cᶜ U)
    (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y) :
    ∃ A, PTrace A ∧ Arc x y A ∧ A \ {x,y} ⊆ U := by
  obtain ⟨p,rfl⟩ := poly.plane hx
  obtain ⟨q,rfl⟩ := poly.plane hy
  obtain ⟨S,hs,rfl⟩ := poly
  obtain ⟨A,B,a,sub⟩ := polygonAccess S hs j U u p q (OnePoint.coe_injective.mem_set_image.mp hx)
    (.inl (OnePoint.coe_injective.mem_set_image.mp hy))
    (fun e ↦ ne (congrArg OnePoint.some e))
  refine ⟨_,PTrace.polygonal a.2.2,a.2.1.lift,?_⟩
  rintro _ ⟨⟨z,hz,rfl⟩,no⟩
  refine sub ⟨z,⟨hz,?_⟩,rfl⟩
  rintro (rfl|e)
  · exact no (.inl rfl)
  exact no (.inr (congrArg OnePoint.some (mem_singleton_iff.mp e)))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
