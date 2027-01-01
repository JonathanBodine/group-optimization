import GeneralDeltaIP.AstraDisk.PrepareTriangle

/-! # Growing a polygonal disk by one narrow triangle -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

structure Added (U V : Set Sphere) (P A N : Set Plane) (x z : Plane) : Prop where
  disk : PDomain V
  extendsOld : closure U ⊆ closure V
  includePath : P ⊆ shade V
  subset : closure V ⊆ closure U ∪ OnePoint.some '' N
  start : x ∈ lip V
  finish : z ∈ lip V
  exactHit : shade V ∩ A ⊆ (shade U ∩ A) ∪ {x,z}
  retained : lip U ∩ A ⊆ lip V

open scoped OnePoint in
lemma addAlong (h : PDomain U) (poly : PolySet A) (ne : x ≠ z)
    (segIn : seg x z ∩ shade U = {x}) (contacts : seg x z ∩ A ⊆ {x,z})
    (openN : IsOpen B) (inc : seg x z ⊆ B)
    (hd : d ∈ directions (lip U) x) (miss : d ∉ directions A x)
    (ang : Allows (directions (lip U ∪ A) x) d (sight x z)) :
    ∃ V, Added U V (seg x z) A B x z := by
  obtain ⟨y,det,base,dis,hit,nb⟩ := tri.prepare h poly ne segIn contacts openN inc hd miss ang
  obtain ⟨T,j,t,sub⟩ := triangleDisk det
  have k := PDomain.make (tri.trace _ _ _) j t
  have rim : triEdges x y z ⊆ lip T := by
    rw [lip,j.frontier t]
    exact fun _ m ↦ ⟨_,m,rfl⟩
  have incl : shade T ⊆ tri x y z := fun _ m ↦ OnePoint.coe_injective.mem_set_image.mp (sub m)
  have pole : ∞ ∉ closure T := fun m ↦ OnePoint.infty_notMem_image_coe (sub m)
  have both : seg x y ⊆ lip U ∩ lip T :=
    subset_inter base (subset_union_left.trans rim)
  have meet : shade U ∩ shade T = seg x y := Subset.antisymm
    (fun _ m ↦ dis ⟨incl m.2,m.1⟩) (both.trans (inter_subset_inter lip_sub lip_sub))
  obtain ⟨V,v,eq,left,_⟩ := h.attach k (tri.need det).1 meet both pole
  have endpt : z ∈ lip V := by
    have hz := rim (show z ∈ triEdges x y z from .inr (.inl (right_mem_segment ..)))
    have off : z ∉ shade U := fun h ↦ ne.symm (segIn.le ⟨right_mem_segment ..,h⟩)
    exact k.keep _ hz off v (eq.trans (union_comm ..))
  have sh : shade V = shade U ∪ shade T := by rw [shade,eq,preimage_union]; rfl
  refine ⟨V,v,subset_union_left.trans eq.ge,?_,eq.le.trans
    (union_subset_union Subset.rfl (sub.trans (image_mono nb))),left,endpt,?_,?_⟩
  · rw [sh]
    exact ((subset_union_left.trans subset_union_right).trans rim).trans
      (lip_sub.trans subset_union_right)
  · rintro p ⟨m,a⟩
    rcases sh.le m with u|t
    · exact .inl ⟨u,a⟩
    exact .inr (hit ⟨incl t,a⟩)
  rintro p ⟨m,a⟩
  by_cases off : p ∉ shade T
  · exact h.keep _ m off v eq
  rcases hit ⟨incl (not_not.mp off),a⟩ with e|e
  · exact e.symm ▸ left
  exact (mem_singleton_iff.mp e).symm ▸ endpt

lemma addSegment (h : PDomain U) (poly : PolySet A) (ne : x ≠ z)
    (segIn : seg x z ∩ shade U = {x}) (contacts : seg x z ∩ A ⊆ {z})
    (openN : IsOpen B) (inc : seg x z ⊆ B) :
    ∃ V, Added U V (seg x z) A B x z := by
  have off : x ∉ A := fun m ↦ ne (contacts ⟨left_mem_segment ..,m⟩)
  have atLip : x ∈ lip U := by
    rw [h.lip]
    refine ⟨(segIn.ge rfl).2,?_⟩
    intro m
    have cl : x ∈ closure (seg x z \ {x,z}) := by
      have a := straightArm ne
      have hm : (x : Sphere) ∈ closure (OnePoint.some '' (seg x z \ {x,z})) := by
        rw [image_sdiff OnePoint.coe_injective,image_pair,a.remove.2]
        exact Arc.left a
      have k := OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage
        (show x ∈ OnePoint.some ⁻¹' closure (OnePoint.some '' (seg x z \ {x,z})) from hm)
      rwa [preimage_image_eq _ OnePoint.coe_injective] at k
    obtain ⟨p,hp,u,no⟩ := _root_.mem_closure_iff.mp cl _ (finitePart_open h.openSide) m
    exact no (.inl (segIn.le ⟨u,subset_closure hp⟩))
  have many : (directions (lip U) x).Nontrivial := by
    obtain ⟨d,w,ne,eq⟩ := h.pair atLip
    exact ⟨d,by simp [eq],w,by simp [eq],ne⟩
  have out : sight x z ∉ directions (lip U) x :=
    clearDir ne.symm (fun _ m ↦ segIn.le ⟨m.1,lip_sub m.2⟩)
  obtain ⟨d,hd,ang⟩ := sectorChoice (h.poly.dirs x) (fun _ m ↦ m.1) many (sight.norm ne) out
  apply addAlong h poly ne segIn (contacts.trans (subset_insert ..)) openN inc hd
  · rw [radial.none off]; simp
  rwa [PolySet.unionDirs h.poly poly,radial.none off,union_empty]

end GroupOptimization.GeneralDeltaIP.Astra.Disk
