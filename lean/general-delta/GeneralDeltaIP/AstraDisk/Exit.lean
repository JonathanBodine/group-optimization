import GeneralDeltaIP.AstraDisk.CornerBox

/-! # Clip a polygonal arm at its first contact with a disk -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

lemma Arc.tail {p q : Sphere} {C : Set Sphere} (a : Arc p q C) (pc : PTrace C)
    (h : PDomain U) (hit : p ∈ U) (off : q ∉ closure U) :
    ∃ z ∈ frontier U, ∃ T ⊆ C, PTrace T ∧ Arc z q T ∧ T ∩ closure U = {z} := by
  obtain ⟨f,hf,hi,rfl,rfl,rfl⟩ := a.reverse
  let S := f ⁻¹' closure U
  have one : (1 : unitInterval) ∈ S := subset_closure hit
  have compact : IsCompact S := (isClosed_closure.preimage hf).isCompact
  obtain ⟨t,ht,min⟩ := compact.exists_isLeast ⟨_,one⟩
  have ne : t ≠ 0 := by rintro rfl; exact off ht
  let T := f '' Iic t
  have b : Arc (f 0) (f t) T := Arc.prefix hf hi ne
  have eq : T ∩ closure U = {f t} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨b.right,ht⟩)
    rintro _ ⟨⟨s,hs,rfl⟩,h⟩
    exact congrArg f (le_antisymm hs (min h))
  have tr : PTrace (T ∪ f '' Ici t) := by
    rw [show T = f '' Iic t from rfl,← image_union,Iic_union_Ici,image_univ]
    exact pc
  have poly : PTrace T := by
    apply tr.clip b.closed (isClosed_Ici.isCompact.image hf).isClosed
    unfold T
    rw [← image_inter hi,inter_comm,Ici_inter_Iic,Icc_self,image_singleton]
    exact finite_singleton _
  refine ⟨f t,?_,T,image_subset_range ..,poly,b.reverse,eq⟩
  rw [h.openSide.frontier_eq]
  refine ⟨ht,?_⟩
  intro inside
  have cl : f t ∈ closure (T \ {f 0,f t}) := by
    rw [b.remove.2]
    exact b.right
  obtain ⟨z,hz,hz',no⟩ := _root_.mem_closure_iff.mp cl U h.openSide inside
  exact no (.inr (eq.le ⟨hz',subset_closure hz⟩))

lemma Arm.tail (a : Arm x y A) (p : PolySet A) (h : PDomain U)
    (hit : (x : Sphere) ∈ U) (off : y ∉ shade U) :
    ∃ z ∈ lip U, ∃ T ⊆ A, PolySet T ∧ Arm z y T ∧ T ∩ shade U = {z} ∧ x ∉ T := by
  obtain ⟨z,hz,T,sub,q,b,eq⟩ := Arc.tail a p h hit off
  obtain ⟨w,rfl⟩ := h.1.plane hz
  obtain ⟨B,rfl⟩ := sub_plane sub
  refine ⟨w,hz,B,(fun u m ↦ OnePoint.coe_injective.mem_set_image.mp (sub ⟨u,m,rfl⟩)),q,b,?_,?_⟩
  · refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨Arm.left b,lip_sub hz⟩)
    intro u hu
    exact OnePoint.coe_injective (mem_singleton_iff.mp (eq.le ⟨⟨u,hu.1,rfl⟩,hu.2⟩))
  intro m
  have e : (x : Sphere) = w := eq.le ⟨⟨_,m,rfl⟩,subset_closure hit⟩
  exact h.2.2.2.1 hit (e.symm ▸ hz)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
