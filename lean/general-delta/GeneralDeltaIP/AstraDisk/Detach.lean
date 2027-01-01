import GeneralDeltaIP.AstraDisk.Reseal
import GeneralDeltaIP.AstraDisk.Rotation
import GeneralDeltaIP.AstraDisk.Branch

/-! # The complementary arc and the unique departing half-edge -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J K T : E → Set Plane} {W P : Set Plane}
    {x y z d : Plane} {S B : Set E} {U V N : Set Sphere} {s : E → Plane}
    {Y : E → Set Plane}

def arcs (J : E → Set Plane) (S : Set E) := ⋃ i ∈ S, J i

lemma arcs.inc {i : E} (m : i ∈ S) : J i ⊆ arcs J S :=
  subset_biUnion_of_mem m

lemma arcs.mem {z : Plane} : z ∈ arcs J S ↔ ∃ i ∈ S, z ∈ J i := by
  simp [arcs]

lemma PolySet.closed (h : PolySet P) : IsClosed (OnePoint.some '' P) :=
  (h.compact.image OnePoint.continuous_coe).isClosed

lemma Extra.complement [Finite E] (h : Extra a b J W P x y)
    (c : Jordan (OnePoint.some '' (P ∪ arcs J S))) : Arm x y (arcs J S) := by
  rw [image_union] at c
  obtain ⟨r,_,_⟩ := c.arcComplement h.arc subset_union_left
  have poly : PolySet (arcs J S) := PolySet.biUnion (toFinite S) (fun i _ ↦ (h.graph.edge i).1)
  have sub : closure ((OnePoint.some '' P ∪ OnePoint.some '' arcs J S) \ OnePoint.some '' P) ⊆
      OnePoint.some '' arcs J S := closure_minimal
    (fun _ m ↦ m.1.resolve_left m.2) (PolySet.closed poly)
  have eq := Subset.antisymm sub (by
    rintro _ ⟨w,m,rfl⟩
    by_cases e : w ∈ P
    · obtain ⟨i,_,k⟩ := arcs.mem.mp m
      rcases h.vertices.le ⟨e,h.joint i ⟨e,k⟩⟩ with d|d
      · rw [d]
        exact Arc.left r
      rw [mem_singleton_iff.mp d]
      exact Arc.right r
    exact subset_closure ⟨.inr ⟨w,m,rfl⟩,fun k ↦ e (OnePoint.coe_injective.mem_set_image.mp k)⟩)
  rwa [eq] at r

lemma Extra.depart [Finite E] (h : Extra a b J W P x y) (r : Arm x y (arcs J S)) :
    ∃! i, i ∈ S ∧ a i = x := by
  obtain ⟨i,m,k⟩ := arcs.mem.mp (Arm.left r)
  refine ⟨i,⟨m,(h.atX i).mp k⟩,?_⟩
  have poly : PolySet (arcs J S) := PolySet.biUnion (toFinite S) (fun j _ ↦ (h.graph.edge j).1)
  obtain ⟨d,hd⟩ := Arm.one r poly
  have dir (j) (n : j ∈ S) (l : x ∈ J j) : d ∈ directions (J j) x := by
    obtain ⟨w,e⟩ := h.graph.one h.left l
    have mem : w ∈ directions (J j) x := e.ge rfl
    have eq : w = d := hd.le (Schoenflies.localDirs_mono (arcs.inc n) mem)
    exact eq ▸ mem
  rintro j ⟨n,e⟩
  exact h.graph.eq_of_direction (dir j n ((h.atX j).mpr e)) (dir i m k)

lemma Arm.initial {A B C : Set Plane} (r : Arm x z A) (b : Arm x z B)
    (closed : PolySet C) (sub : A ⊆ B ∪ C) (hit : B ∩ C ⊆ {z}) : A = B := by
  suffices s : A ⊆ B from OnePoint.coe_injective.image_injective (r.eq_of_subset b (image_mono s))
  by_contra no
  obtain ⟨w,m,k⟩ := Set.not_subset.mp no
  have mem : (A \ {x,z} ∩ B).Nonempty := by
    by_contra n
    have sub' : A \ {x,z} ⊆ C := fun u hu ↦
      (sub hu.1).resolve_left (fun p ↦ n ⟨u,hu,p⟩)
    have s := closure_minimal (image_mono (f := OnePoint.some) sub') (PolySet.closed closed)
    rw [image_sdiff OnePoint.coe_injective,image_pair,r.remove.2] at s
    exact Arm.ne r (hit ⟨Arm.left b,OnePoint.coe_injective.mem_set_image.mp (s (Arc.left r))⟩)
  obtain ⟨u,p,q⟩ := isPreconnected_closed_iff.mp (Arm.openTrace r).2 B C
    (by
      have cl := b.closed.preimage OnePoint.continuous_coe
      rwa [preimage_image_eq _ OnePoint.coe_injective] at cl)
    closed.compact.isClosed (sdiff_subset.trans sub) mem
    ⟨w,⟨m,by rintro (e|e)
             · exact k (e.symm ▸ Arm.left b)
             exact k ((mem_singleton_iff.mp e).symm ▸ Arm.right b)⟩,(sub m).resolve_left k⟩
  exact p.2 (.inr (hit q))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
