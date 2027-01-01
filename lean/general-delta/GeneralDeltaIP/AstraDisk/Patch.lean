import GeneralDeltaIP.AstraDisk.Stubs

/-! # A replacement disk running to the retained endpoint -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J K T : E → Set Plane} {W P : Set Plane}
    {x y z d : Plane} {S B : Set E} {U V N : Set Sphere} {s : E → Plane}

structure Patch (a b : E → Plane) (J : E → Set Plane) (W P : Set Plane) (x y : Plane)
    (U N : Set Sphere) (s : E → Plane) (T : E → Set Plane) (V : Set Sphere)
    : Prop extends Cutoff a b J W P x y U N s T where
  domain : PDomain V
  subset : closure V ⊆ N
  box : closure U ⊆ closure V
  oldEdge : P ⊆ shade V
  pole : y ∈ lip V
  contactLimit : shade V ∩ debris W x T ⊆ (shade U ∩ debris W x T) ∪ {y}
  boundary : shade V ∩ debris W x T ⊆ lip V

lemma Cutoff.grow [Finite E] (h : Cutoff a b J W P x y U N s T)
    (openN : IsOpen N) (inc : OnePoint.some '' P ⊆ N) :
    ∃ V, Patch a b J W P x y U N s T V := by
  obtain ⟨d,B,t⟩ := h.edge
  obtain ⟨C,path⟩ := t.arc.asChain t.tail
  obtain ⟨V,g⟩ := growPath h.dom (finitePart_open openN) path h.debrisPoly t.point t.meet.le
    ((inter_subset_inter_left _ t.sub).trans h.onlyY)
    (t.sub.trans (image_subset_iff.mp inc))
  refine ⟨V,h,g.disk,g.nbhd.trans (union_subset h.localBox (image_preimage_subset ..)),
    g.previous,?_,g.last,g.limit,?_⟩
  · exact t.cover.trans (union_subset (preimage_mono g.previous) g.path)
  intro z m
  rcases g.limit m with k|k
  · exact g.preserve ⟨h.rimHits k,m.2⟩
  exact (mem_singleton_iff.mp k).symm ▸ g.last

namespace Patch

variable (h : Patch a b J W P x y U N s T V)
include h

lemma oldVertices : shade V ∩ (W \ {x}) ⊆ {y} := by
  rintro z ⟨m,k⟩
  rcases h.contactLimit ⟨m,.inl k⟩ with g|g
  · exact (k.2 (h.empty ⟨g.1,k.1⟩)).elim
  exact g

lemma meets (i : E) : T i ∩ shade V ⊆ {s i,y} := by
  rintro z ⟨m,k⟩
  rcases h.contactLimit ⟨k,.inr (mem_iUnion.mpr ⟨i,m⟩)⟩ with g|g
  · by_cases e : a i = x
    · exact .inl ((h.moved i e).meet.le ⟨m,g.1⟩)
    exact (Set.disjoint_left.mp (h.fixed i e).1 (h.sub i m) g.1).elim
  exact .inr g

lemma point (i : E) (e : a i = x) : s i ∈ lip V :=
  h.boundary ⟨h.box (lip_sub (h.moved i e).point),
    .inr (mem_iUnion.mpr ⟨i,Arm.left (h.tail i).2⟩)⟩

lemma trimMeet (i : E) (e : a i = x) : T i ∩ shade V = {s i} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨Arm.left (h.tail i).2,lip_sub (h.point i e)⟩)
  rintro z m
  rcases h.meets i m with n|n
  · exact n
  have mem : y ∈ J i := (mem_singleton_iff.mp n) ▸ h.sub i m.1
  exact (h.source.ne (e.symm.trans ((h.source.atY i).mp mem))).elim

lemma untouched (i : E) (e : a i ≠ x) : J i ∩ shade V ⊆ {y} := by
  rintro z ⟨m,k⟩
  have t := h.fixed i e
  have k' := h.contactLimit ⟨k,.inr (mem_iUnion.mpr ⟨i,t.2.2.ge m⟩)⟩
  exact k'.resolve_left (fun n ↦ Set.disjoint_left.mp t.1 m n.1)

end Patch

end GroupOptimization.GeneralDeltaIP.Astra.Disk
