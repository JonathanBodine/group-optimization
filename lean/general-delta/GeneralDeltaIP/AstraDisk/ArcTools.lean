import GeneralDeltaIP.AstraDisk.Arcs

/-! # Cutting a circle at two points and joining arcs -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


variable {x y z : Sphere} {A B C : Set Sphere}

lemma Arc.left (h : Arc x y A) : x ∈ A := h.ends (by simp)
lemma Arc.right (h : Arc x y A) : y ∈ A := h.ends (by simp)

lemma Arc.ne (h : Arc x y A) : x ≠ y := by
  obtain ⟨_,_,hi,rfl,rfl,_⟩ := h
  exact hi.ne zero_ne_one

lemma Arc.reverse (h : Arc x y A) : Arc y x A := by
  obtain ⟨f,hf,hi,rfl,rfl,rfl⟩ := h
  refine ⟨f ∘ unitInterval.symm, hf.comp unitInterval.symmHomeomorph.continuous,
    hi.comp unitInterval.symmHomeomorph.injective, by simp, by simp, ?_⟩
  exact unitInterval.symmHomeomorph.surjective.range_comp _

lemma Arc.image {f : Sphere → Sphere} (h : Arc x y A)
    (hf : Continuous f) (hi : Function.Injective f) : Arc (f x) (f y) (f '' A) := by
  obtain ⟨g,hg,hgi,rfl,rfl,rfl⟩ := h
  exact ⟨f ∘ g,hf.comp hg,hi.comp hgi,rfl,rfl,range_comp _ _⟩

lemma lifted_arc {S : Set Plane} (i : S ≃ₜ C) {u v : S} {P : Set Plane}
    (h : Schoenflies.IsArcBetween P u.val v.val) (hs : P ⊆ S) :
    Arc (i u).val (i v).val ((fun p : S ↦ (i p).val) '' (Subtype.val ⁻¹' P)) := by
  obtain ⟨g,hg,hgi,rfl,h₀,h₁⟩ := h
  let f : unitInterval → S := fun t ↦ ⟨g t.val, hs (mem_image_of_mem _ t.property)⟩
  have hf : Continuous f := hg.domRestrict.subtype_mk _
  refine ⟨fun t ↦ (i (f t)).val, continuous_subtype_val.comp (i.continuous.comp hf), ?_, ?_, ?_, ?_⟩
  · intro a b e
    exact Subtype.ext (hgi a.property b.property (congrArg Subtype.val (i.injective (Subtype.ext e))))
  · exact congrArg Subtype.val (congrArg i (Subtype.ext h₀))
  · exact congrArg Subtype.val (congrArg i (Subtype.ext h₁))
  · ext w
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨f a, ⟨a.val, a.property,rfl⟩,rfl⟩
    · rintro ⟨p, ⟨a,ha,e⟩,rfl⟩
      exact ⟨⟨a,ha⟩, congrArg Subtype.val (congrArg i (Subtype.ext e))⟩

lemma Jordan.twoArcs (h : Jordan C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    ∃ A B, Arc x y A ∧ Arc x y B ∧ A ∪ B = C ∧ A ∩ B = {x,y} := by
  let i := h.some.symm
  let j := fun p : ↥Rim ↦ (i p).val
  have hj : Function.Injective j := Subtype.val_injective.comp i.injective
  let u := i.symm ⟨x,hx⟩
  let v := i.symm ⟨y,hy⟩
  have hu : j u = x := congrArg Subtype.val (i.apply_symm_apply _)
  have hv : j v = y := congrArg Subtype.val (i.apply_symm_apply _)
  have huv : u.val ≠ v.val := fun e ↦ hne (hu.symm.trans ((congrArg j (Subtype.ext e)).trans hv))
  obtain ⟨P,Q,hP,hQ,hc,hd⟩ := (planeJordan (Homeomorph.refl Rim)).two_arcs u.property v.property huv
  have ha := lifted_arc i (u := u) (v := v) hP (subset_union_left.trans hc.le)
  have hb := lifted_arc i (u := u) (v := v) hQ (subset_union_right.trans hc.le)
  change Arc (j u) (j v) _ at ha hb
  rw [hu,hv] at ha hb
  refine ⟨_,_,ha,hb,?_,?_⟩
  · rw [← image_union, ← preimage_union, hc, Subtype.coe_preimage_self, image_univ]
    exact (i.surjective.range_comp Subtype.val).trans Subtype.range_coe
  · rw [← image_inter hj, ← preimage_inter, hd]
    have he : (Subtype.val ⁻¹' {u.val,v.val} : Set ↥Rim) = {u,v} := by
      ext a
      simp [Subtype.ext_iff]
    rw [he, image_pair]
    exact congrArg₂ (fun a b : Sphere ↦ ({a,b} : Set Sphere)) hu hv

lemma Arc.concatenate (h : Arc x y A) (h' : Arc y z B)
    (hm : ∀ w ∈ A, w ∈ B → w = y) (hp : ∃ p, p ∉ A ∪ B) : Arc x z (A ∪ B) := by
  obtain ⟨S,_,i,_⟩ := planeChart hp
  let j := fun u : ↥(A ∪ B) ↦ (i u).val
  have hj : Function.Injective j := Subtype.val_injective.comp i.injective
  let a : ↥(A ∪ B) := ⟨x,Or.inl h.left⟩
  let b : ↥(A ∪ B) := ⟨y,Or.inl h.right⟩
  let c : ↥(A ∪ B) := ⟨z,Or.inr h'.right⟩
  have ha := h.in_chart i subset_union_left a.property b.property
  have hb := h'.in_chart i subset_union_right b.property c.property
  have he := ha.concatenate hb (by
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
    have huv : v = u := hj e
    subst v
    exact congrArg j (Subtype.ext (hm _ hu hv)))
  rw [← image_union, ← preimage_union, Subtype.coe_preimage_self, image_univ] at he
  have hjS : range j = S := (i.surjective.range_comp Subtype.val).trans Subtype.range_coe
  change Schoenflies.IsArcBetween (range j) (i a).val (i c).val at he
  rw [hjS] at he
  have ht := lifted_arc i.symm (u := i a) (v := i c) he (Subset.refl S)
  rw [i.symm_apply_apply, i.symm_apply_apply, Subtype.coe_preimage_self, image_univ] at ht
  have hr := (i.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  exact hr ▸ ht

end GroupOptimization.GeneralDeltaIP.Astra.Disk
