import GeneralDeltaIP.AstraDisk.Detach
import GeneralDeltaIP.AstraDisk.ExteriorSides

/-! # Cutting a selected cycle at the surviving contact -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J K T : E → Set Plane} {W P : Set Plane}
    {x y z d : Plane} {S B : Set E} {U V N : Set Sphere} {s : E → Plane}
    {Y : E → Set Plane}

namespace Repair

variable [Finite E] (h : Repair a b J W P x y U N s T V Y)
include h

lemma retained (r : Arm x y (arcs J S)) :
    ∃ i, i ∈ S ∧ a i = x ∧ Arm y (s i) (arcs T S) ∧
      arcs T S ∩ shade V ⊆ {y,s i} ∧
      arcs J S = seg x (s i) ∪ arcs T S ∧
      arcs (reseal a x T Y) S = Y i ∪ arcs T S := by
  obtain ⟨i,⟨m,e⟩,uniq⟩ := h.source.depart r
  have poly : PolySet (arcs J S) :=
    PolySet.biUnion (toFinite S) (fun j _ ↦ (h.source.graph.edge j).1)
  have con := h.contact i e
  have mid : s i ∈ arcs J S \ {x,y} := by
    refine ⟨arcs.inc m con.1,?_⟩
    rintro (w|w)
    · exact con.2 (w.symm ▸ h.source.left)
    exact con.2 ((mem_singleton_iff.mp w).symm ▸ h.source.right)
  have t := h.moved i e
  have un : arcs J S = seg x (s i) ∪ arcs T S := by
    refine Subset.antisymm ?_ (union_subset
      ((subset_union_left.trans t.old.ge).trans (arcs.inc m)) ?_)
    · intro z hz
      obtain ⟨j,n,k⟩ := arcs.mem.mp hz
      by_cases f : a j = x
      · obtain rfl := uniq j ⟨n,f⟩
        exact (t.old.le k).imp_right (fun l ↦ arcs.inc m l)
      exact .inr (arcs.inc n ((h.fixed j f).2.2.ge k))
    intro z hz
    obtain ⟨j,n,k⟩ := arcs.mem.mp hz
    exact arcs.inc n (h.sub j k)
  have hit : seg x (s i) ∩ arcs T S ⊆ {s i} := by
    rintro z ⟨hz,w⟩
    obtain ⟨j,n,k⟩ := arcs.mem.mp w
    by_cases f : a j = x
    · have eq := uniq j ⟨n,f⟩
      exact t.meet.le ⟨eq ▸ k,t.stub hz⟩
    exact (Set.disjoint_left.mp (h.fixed j f).1 (h.sub j k) (t.stub hz)).elim
  obtain ⟨A,B,l,p,cover,meet,_,q⟩ := Arm.bisect r poly mid
  have first := (straightArm (show x ≠ s i from fun k ↦ mid.2 (.inl k.symm))).initial l q
    ((subset_union_left.trans un.ge).trans cover.ge) meet.le
  subst A
  have tail : B = arcs T S := by
    ext z
    by_cases k : z ∈ seg x (s i)
    · constructor
      · intro w
        have eq : z = s i := meet.le ⟨k,w⟩
        exact eq.symm ▸ arcs.inc m (Arm.left t.arc)
      intro w
      have eq : z = s i := hit ⟨k,w⟩
      exact eq.symm ▸ Arm.right p
    exact ⟨fun w ↦ (un.le (cover.le (.inr w))).resolve_left k,
      fun w ↦ (cover.ge (un.ge (.inr w))).resolve_left k⟩
  subst B
  refine ⟨i,m,e,p,?_,un,?_⟩
  · rintro z ⟨hz,w⟩
    obtain ⟨j,n,k⟩ := arcs.mem.mp hz
    by_cases f : a j = x
    · exact .inr ((h.trimMeet i e).le ⟨(uniq j ⟨n,f⟩) ▸ k,w⟩)
    exact .inl (h.untouched j f ⟨h.sub j k,w⟩)
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · intro z hz
    obtain ⟨j,n,k⟩ := arcs.mem.mp hz
    rw [reseal] at k
    split at k
    · rename_i f
      exact k.imp (fun w ↦ (uniq j ⟨n,f⟩) ▸ w) (fun w ↦ arcs.inc n w)
    exact .inr (arcs.inc n k)
  · apply Subset.trans _ (arcs.inc m)
    rw [reseal,ite_eq_left e]
    exact subset_union_left
  intro z hz
  obtain ⟨j,n,k⟩ := arcs.mem.mp hz
  apply arcs.inc n
  rw [reseal]
  split
  · exact .inr k
  exact k

end Repair

end GroupOptimization.GeneralDeltaIP.Astra.Disk
