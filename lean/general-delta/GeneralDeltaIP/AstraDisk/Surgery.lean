import GeneralDeltaIP.AstraDisk.Retained

/-! # Comparison of cycles across a contraction -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J K T : E → Set Plane} {W P : Set Plane}
    {x y z d : Plane} {S B : Set E} {U V N : Set Sphere} {s : E → Plane}
    {Y : E → Set Plane}

lemma exteriorArc {A D : Set Plane} (m : A ∩ shade V ⊆ {y,z})
    (u : y ∈ lip V) (v : z ∈ lip V) (inc : A ⊆ D) (out : D ⊆ shade V ∪ A) :
    (closure V)ᶜ ∩ OnePoint.some '' D = OnePoint.some '' A \ {(y : Sphere),(z : Sphere)} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨n,w,d,rfl⟩
    refine ⟨⟨_,(out d).resolve_left n,rfl⟩,?_⟩
    rintro (e|e)
    · exact n (e.symm ▸ (show (y : Sphere) ∈ closure V from lip_sub u))
    exact n ((mem_singleton_iff.mp e).symm ▸ (show (z : Sphere) ∈ closure V from lip_sub v))
  rintro _ ⟨⟨w,a,rfl⟩,no⟩
  refine ⟨fun hz ↦ no ?_,⟨_,inc a,rfl⟩⟩
  rcases m ⟨a,hz⟩ with e|e
  · exact .inl (congrArg OnePoint.some e)
  exact .inr (congrArg OnePoint.some (mem_singleton_iff.mp e))

namespace Repair
variable (h : Repair a b J W P x y U N s T V Y)
include h

lemma circle [Finite E] (c : Jordan (OnePoint.some '' (P ∪ arcs J S))) :
    Jordan (OnePoint.some '' arcs (reseal a x T Y) S) ∧
      ∀ p q, p ∉ N → q ∉ N →
      (SameSide (P ∪ arcs J S) p q ↔ SameSide (arcs (reseal a x T Y) S) p q) := by
  obtain ⟨i,_,e,r,hit,old,new⟩ := h.retained (h.source.complement c)
  have t := h.line i e
  have eq : Y i ∩ arcs T S = {y,s i} := by
    refine Subset.antisymm (fun w m ↦ hit ⟨m.2,h.inside i e m.1⟩)
      (insert_subset ⟨Arm.left t.2,Arm.left r⟩
        (singleton_subset_iff.mpr ⟨Arm.right t.2,Arm.right r⟩))
  have j : Jordan (OnePoint.some '' arcs (reseal a x T Y) S) := by
    rw [new,image_union]
    have poly : PolySet (arcs T S) := PolySet.biUnion (toFinite S) (fun j _ ↦ (h.tail j).1)
    exact t.2.join r (by rw [← image_inter OnePoint.coe_injective,eq,image_pair])
      (PTrace.union t.1 poly).omit
  have com := exteriorArc hit h.pole (h.point i e)
    (show arcs T S ⊆ P ∪ arcs J S from
      (subset_union_right.trans old.ge).trans subset_union_right)
    (union_subset (h.oldEdge.trans subset_union_left)
      (old.le.trans (union_subset_union
        ((h.moved i e).stub.trans (preimage_mono h.box)) Subset.rfl)))
  have after := exteriorArc hit h.pole (h.point i e)
    (show arcs T S ⊆ arcs (reseal a x T Y) S from subset_union_right.trans new.ge)
    (new.le.trans (union_subset_union (h.inside i e) Subset.rfl))
  exact ⟨j,fun _ _ u v ↦ exteriorSides h.domain h.pole (h.point i e) r
    (com.ge.trans inter_subset_left) c j com after (mt (@h.subset _) u) (mt (@h.subset _) v)⟩

lemma disjointCycle (g : Disjoint P (arcs J S)) :
    arcs (reseal a x T Y) S = arcs J S ∧ Disjoint (shade V) (arcs J S) := by
  have no (i) (m : i ∈ S) : a i ≠ x := fun e ↦ Set.disjoint_left.mp g
    (Arm.left h.source.arc) (arcs.inc m ((h.source.atX i).mpr e))
  constructor
  · exact iUnion₂_congr (fun i m ↦ h.same i (no i m))
  apply Set.disjoint_left.mpr
  intro w u m
  obtain ⟨i,n,k⟩ := arcs.mem.mp m
  have eq : w = y := h.untouched i (no i n) ⟨k,u⟩
  exact Set.disjoint_left.mp g (Arm.right h.source.arc) (eq ▸ m)

lemma support (S : Set E) : arcs (reseal a x T Y) S ⊆ shade V ∪ arcs J S := by
  intro w u
  obtain ⟨i,n,k⟩ := arcs.mem.mp u
  exact (h.insideOrOld i k).imp_right fun l ↦ arcs.inc n l

end Repair

end GroupOptimization.GeneralDeltaIP.Astra.Disk
