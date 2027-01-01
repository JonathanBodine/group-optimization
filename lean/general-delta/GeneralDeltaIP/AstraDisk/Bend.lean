import GeneralDeltaIP.AstraDisk.Bisector

/-! # Local replacement arcs lie strictly in the chosen sector -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

variable {N : Set Plane} {e e' : Plane × Plane} {p q : Plane}

def Center (y : Plane) (e : Plane × Plane) (p : Plane) :=
  0 < det (sight y e.1) (p-y) ∧ 0 < det (p-y) (sight y e.2)

lemma Center.angle (c : Center y e p) : p-y ∈ arcCCW (sight y e.1) (sight y e.2) :=
  .inl c

lemma Center.bend (c : Center y e p) (m : q ∈ Disk.bend e p) (no : q ∉ ({e.1,e.2} : Set Plane)) :
    q-y ∈ arcCCW (sight y e.1) (sight y e.2) := by
  by_cases eq : q = p
  · exact eq.symm ▸ c.angle
  rcases m with m|m
  · obtain ⟨h,k⟩ := sectorPos c.1 m
    exact arcCCW_trans (.inl ⟨k (fun e ↦ no (.inl e)),h eq⟩) c.angle
  obtain ⟨h,k⟩ := sectorNeg c.2 m
  have sub : q-y ∈ arcCCW (p-y) (sight y e.2) := .inl ⟨h eq,k (fun e ↦ no (.inr e))⟩
  exact mem_arcCCW_rotate.mp (arcCCW_trans (mem_arcCCW_rotate.mpr c.angle)
    (mem_arcCCW_rotate.mpr sub))

lemma Center.meet (c : Center y e p) : seg e.1 p ∩ seg e.2 p = {p} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨right_mem_segment ..,right_mem_segment ..⟩)
  rintro z ⟨l,m⟩
  by_contra off
  have h := (sectorPos c.1 l).1 off
  have k := (sectorNeg c.2 m).1 off
  rw [det_comm] at h
  exact (neg_pos.mp h).not_ge k.le

lemma Turn.out (s : Turn N y e) (off : y ∉ N) (a : q-y ∈ arcCCW (sight y e.1) (sight y e.2)) :
    q ∉ N := by
  intro m
  have ne : q ≠ y := fun h ↦ off (h ▸ m)
  exact s.2.2.2.2.2 _ (mem_image_of_mem (sight y) m)
    ((dir_mem_arcCCW_iff (sub_ne_zero.mpr ne)).mpr a)

lemma Turn.separate (s : Turn N y e) (s' : Turn N y e') (off : y ∉ N)
    (inj : InjOn (sight y) N) (ne : e ≠ e') :
    Disjoint (arcCCW (sight y e.1) (sight y e.2))
      (arcCCW (sight y e'.1) (sight y e'.2)) := by
  have all : ∀ v ∈ sight y '' N, IsDirection v := by
    rintro _ ⟨z,m,rfl⟩
    exact sight.norm fun e ↦ off (e.symm ▸ m)
  apply arcCCW_disjoint_of_isSectorPair all s.2.2 s'.2.2
  by_contra! eq
  exact ne (Prod.ext (inj s.1 s'.1 eq.1) (inj s.2.1 s'.2.1 eq.2))

lemma Turn.apart (s : Turn N y e) (s' : Turn N y e') (off : y ∉ N)
    (inj : InjOn (sight y) N) (ne : e ≠ e') (c : Center y e p) (c' : Center y e' q) :
    p ≠ q ∧ bend e p ∩ bend e' q ⊆ {e.1,e.2} ∩ {e'.1,e'.2} := by
  have dis := Set.disjoint_left.mp (s.separate s' off inj ne)
  constructor
  · rintro rfl
    exact dis c.angle c'.angle
  rintro v ⟨m,n⟩
  by_cases mem : v ∈ N
  · exact ⟨by_contra fun h ↦ s.out off (c.bend m h) mem, by_contra fun h ↦ s'.out off (c'.bend n h) mem⟩
  have h : v ∉ ({e.1,e.2} : Set Plane) := fun hit ↦
    mem (insert_subset s.1 (singleton_subset_iff.mpr s.2.1) hit)
  have h' : v ∉ ({e'.1,e'.2} : Set Plane) := fun hit ↦
    mem (insert_subset s'.1 (singleton_subset_iff.mpr s'.2.1) hit)
  exact (dis (c.bend m h) (c'.bend n h')).elim

end GroupOptimization.GeneralDeltaIP.Astra.Disk
