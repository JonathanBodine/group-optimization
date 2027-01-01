import GeneralDeltaIP.AstraDisk.ArcTools
import GeneralDeltaIP.AstraDisk.Side

/-! # Producing two disjoint arcs between disjoint closed disks -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Topology Filter EuclideanGeometry
open scoped OnePoint


variable {x y : Sphere} {U V C D A : Set Sphere}

lemma twoPointChart (hne : x ≠ y) :
    ∃ m : Sphere ≃ₜ Sphere, m x = ∞ ∧ m y = ↑(0 : Plane) := by
  obtain ⟨m,h⟩ := movePole x
  obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp
    (show m y ≠ ∞ from fun e ↦ hne (m.injective (h.trans e.symm)))
  let g := (Homeomorph.addLeft (-z)).onePointCongr
  refine ⟨m.trans g, by rw [Homeomorph.trans_apply,h]; rfl, ?_⟩
  rw [Homeomorph.trans_apply, ← hz]
  change ↑(-z + z) = (_ : Sphere)
  rw [neg_add_cancel]

lemma equatorJordan : Jordan equator :=
  ⟨(OnePoint.isOpenEmbedding_coe.toIsEmbedding.homeomorphImage Rim).symm⟩

lemma referencePoints : ∃ u v : Sphere, u ∈ equator ∧ v ∈ equator ∧ u ≠ v := by
  let a := roundPoint 0
  let b := roundPoint (1 / 2)
  refine ⟨↑a.val, ↑b.val, mem_image_of_mem _ a.property, mem_image_of_mem _ b.property, ?_⟩
  intro h
  have he : (0 : ℝ) = 1 / 2 := roundPoint_inj (by simp) (by norm_num)
    (Subtype.ext (OnePoint.coe_injective h))
  norm_num at he

lemma twoPaths (hne : x ≠ y) :
    ∃ A B, Arc x y A ∧ Arc x y B ∧ A ∩ B = {x,y} := by
  obtain ⟨u,v,hu,hv,hne'⟩ := referencePoints
  obtain ⟨A,B,ha,hb,_,hd⟩ := equatorJordan.twoArcs hu hv hne'
  obtain ⟨m,hm,hm'⟩ := twoPointChart hne'
  obtain ⟨n,hn,hn'⟩ := twoPointChart hne
  let f := m.trans n.symm
  have hfx : f u = x := (congrArg n.symm (hm.trans hn.symm)).trans (n.symm_apply_apply x)
  have hfy : f v = y := (congrArg n.symm (hm'.trans hn'.symm)).trans (n.symm_apply_apply y)
  refine ⟨f '' A,f '' B,?_,?_,?_⟩
  · rw [← hfx, ← hfy]; exact ha.image f.continuous f.injective
  · rw [← hfx, ← hfy]; exact hb.image f.continuous f.injective
  · rw [← image_inter f.injective, hd, image_pair, hfx,hfy]

structure Bridge (C D U V : Set Sphere) where
  a : Sphere
  b : Sphere
  path : Set Sphere
  arc : Arc a b path
  left : a ∈ C
  right : b ∈ D
  hitLeft : ∀ z ∈ path, z ∈ closure U → z = a
  hitRight : ∀ z ∈ path, z ∈ closure V → z = b

private lemma interpolate {s t : unitInterval} (hst : s < t) :
    ∃ g : unitInterval → unitInterval, Continuous g ∧ Function.Injective g ∧
      g 0 = s ∧ g 1 = t ∧ ∀ u, g u ∈ Icc s t := by
  have hst' : s.val < t.val := hst
  let f := fun u : unitInterval ↦ s.val + u.val * (t.val - s.val)
  have h : ∀ u, f u ∈ Icc s.val t.val := by
    intro u
    dsimp [f]
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg u.property.1 (sub_nonneg.mpr hst'.le))
    · linarith [mul_le_of_le_one_left (sub_nonneg.mpr hst'.le) u.property.2]
  let g : unitInterval → unitInterval := fun u ↦
    ⟨f u,s.property.1.trans (h u).1,(h u).2.trans t.property.2⟩
  refine ⟨g, by unfold g f; fun_prop, ?_, ?_, ?_, h⟩
  · intro a b e
    have he : f a = f b := congrArg Subtype.val e
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hst'.ne') (add_left_cancel he))
  · exact Subtype.ext (by simp [g, f])
  · exact Subtype.ext (by simp [g, f])

lemma clip (hC : Jordan C) (hD : Jordan D) (hU : Region Cᶜ U) (hV : Region Dᶜ V)
    (hd : Disjoint (closure U) (closure V)) (hx : x ∈ U) (hy : y ∈ V) (h : Arc x y A) :
    ∃ p : Bridge C D U V, p.path ⊆ A \ {x,y} := by
  obtain ⟨f,hf,hi,rfl,rfl,rfl⟩ := h
  obtain ⟨t, ht, hmin⟩ := ((isClosed_closure.preimage hf).isCompact
    (s := f ⁻¹' closure V)).exists_isLeast ⟨1,subset_closure hy⟩
  obtain ⟨s,⟨hu,hst⟩,hmax⟩ := (((isClosed_closure.preimage hf).inter isClosed_Iic).isCompact
    (s := (f ⁻¹' closure U) ∩ Iic t)).exists_isGreatest ⟨0,subset_closure hx,t.property.1⟩
  have hlt : s < t := lt_of_le_of_ne hst (by rintro rfl; exact disjoint_left.mp hd hu ht)
  have hn : Ioo s t ⊆ f ⁻¹' (U ∪ V)ᶜ := by
    intro z hz h
    exact h.elim (fun e ↦ hz.1.not_ge (hmax ⟨subset_closure e,hz.2.le⟩))
      (fun e ↦ hz.2.not_ge (hmin (subset_closure e)))
  have hc := closure_minimal hn (((hC.isOpen hU).union (hD.isOpen hV)).isClosed_compl.preimage hf)
  rw [closure_Ioo hlt.ne] at hc
  have ha : f s ∈ C := by
    rw [← hC.frontier hU, (hC.isOpen hU).frontier_eq]
    exact ⟨hu,fun e ↦ hc (left_mem_Icc.mpr hlt.le) (Or.inl e)⟩
  have hb : f t ∈ D := by
    rw [← hD.frontier hV, (hD.isOpen hV).frontier_eq]
    exact ⟨ht,fun e ↦ hc (right_mem_Icc.mpr hlt.le) (Or.inr e)⟩
  obtain ⟨g,hg,gi,g₀,g₁,gs⟩ := interpolate hlt
  refine ⟨⟨f s,f t,range (f ∘ g),⟨_, hf.comp hg,hi.comp gi,congrArg f g₀,congrArg f g₁,rfl⟩,
    ha,hb,?_,?_⟩,?_⟩
  · rintro _ ⟨u,rfl⟩ he
    exact congrArg f (le_antisymm (hmax ⟨he,(gs u).2⟩) (gs u).1)
  · rintro _ ⟨u,rfl⟩ he
    exact congrArg f (le_antisymm (gs u).2 (hmin he))
  · rintro _ ⟨u,rfl⟩
    refine ⟨mem_range_self _, fun e ↦ hc (gs u) ?_⟩
    change f (g u) = f 0 ∨ f (g u) = f 1 at e
    rcases e with he | he
    · exact Or.inl (he.symm ▸ hx)
    · exact Or.inr (he.symm ▸ hy)

theorem bridges (hC : Jordan C) (hD : Jordan D) (hU : Region Cᶜ U) (hV : Region Dᶜ V)
    (hd : Disjoint (closure U) (closure V)) :
    ∃ p q : Bridge C D U V, Disjoint p.path q.path := by
  obtain ⟨x,hx⟩ := hU.1.nonempty
  obtain ⟨y,hy⟩ := hV.1.nonempty
  obtain ⟨A,B,ha,hb,hab⟩ := twoPaths (disjoint_iff_forall_ne.mp hd (subset_closure hx)
    (subset_closure hy))
  obtain ⟨p,hp⟩ := clip hC hD hU hV hd hx hy ha
  obtain ⟨q,hq⟩ := clip hC hD hU hV hd hx hy hb
  exact ⟨p,q,disjoint_left.mpr fun z h₁ h₂ ↦ (hp h₁).2 (hab ▸
    show z ∈ A ∩ B from ⟨(hp h₁).1,(hq h₂).1⟩)⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
