import GeneralDeltaIP.AstraDisk.Grow

/-! # Attaching an entire polygonal path by successive triangles -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

structure Grown (U V : Set Sphere) (P A N : Set Plane) (z : Plane) : Prop where
  disk : PDomain V
  previous : closure U ⊆ closure V
  path : P ⊆ shade V
  nbhd : closure V ⊆ closure U ∪ OnePoint.some '' N
  last : z ∈ lip V
  limit : shade V ∩ A ⊆ (shade U ∩ A) ∪ {z}
  preserve : lip U ∩ A ⊆ lip V

lemma growPath (h : PDomain U) (openN : IsOpen D)
    (path : Chain true x y B C) (poly : PolySet A)
    (start : x ∈ lip U) (touch : B ∩ shade U ⊆ {x})
    (avoid : B ∩ A ⊆ {y}) (nb : B ⊆ D) :
    ∃ V, Grown U V B A D y := by
  induction path generalizing A with
  | start =>
    exact ⟨U,h,Subset.rfl,singleton_subset_iff.mpr (lip_sub start),
      subset_union_left,start,subset_union_left,inter_subset_left⟩
  | @step y z B C path last ih =>
    obtain ⟨ne,meet⟩ := last rfl
    have off : z ∉ B := fun m ↦ ne.symm (meet.le ⟨m,right_mem_segment ..⟩)
    have old : B ∩ A ⊆ ∅ := by
      rintro p ⟨m,hp⟩
      have eq : p = z := avoid ⟨.inl m,hp⟩
      exact off (eq ▸ m)
    have sub : B ∩ (A ∪ seg y z) ⊆ {y} := by
      rw [inter_union_distrib_left]
      exact union_subset (old.trans (empty_subset _)) meet.le
    obtain ⟨W,g⟩ := ih (PolySet.union poly (PTrace.segment y z))
      (fun _ m ↦ touch ⟨.inl m.1,m.2⟩) sub (subset_union_left.trans nb)
    have one : seg y z ∩ shade W = {y} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨left_mem_segment ..,lip_sub g.last⟩)
      rintro p ⟨m,hp⟩
      rcases g.limit ⟨hp,.inr m⟩ with old|eq
      · have e : p = x := touch ⟨.inr m,old.1⟩
        exact meet.le ⟨e.symm ▸ path.endpoints.1,m⟩
      exact eq
    have tail : seg y z ∩ A ⊆ {z} := fun _ m ↦ avoid ⟨.inr m.1,m.2⟩
    obtain ⟨V,k⟩ := addSegment g.disk poly ne one tail openN (subset_union_right.trans nb)
    have clean : y ∉ A := fun m ↦ ne (tail ⟨left_mem_segment ..,m⟩)
    refine ⟨V,k.disk,g.previous.trans k.extendsOld,union_subset
      (g.path.trans (preimage_mono k.extendsOld)) k.includePath,
      k.subset.trans (union_subset g.nbhd subset_union_right),k.finish,?_,?_⟩
    · intro p m
      rcases k.exactHit m with old|e|e
      · rcases g.limit ⟨old.1,.inl m.2⟩ with orig|e
        · exact .inl ⟨orig.1,m.2⟩
        exact (clean ((mem_singleton_iff.mp e) ▸ m.2)).elim
      · exact (clean (e ▸ m.2)).elim
      exact .inr e
    exact fun _ m ↦ k.retained ⟨g.preserve ⟨m.1,.inl m.2⟩,m.2⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
