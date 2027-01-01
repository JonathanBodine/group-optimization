import GeneralDeltaIP.AstraDisk.ConvexSide
import GeneralDeltaIP.AstraDisk.Bisector
import Mathlib.Analysis.Convex.Join

/-! # The three sides of a nondegenerate triangle bound a polygonal disk -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

def tri (x y z : Plane) := convexHull ℝ ({x,y,z} : Set Plane)
def triEdges (x y z : Plane) := seg x y ∪ (seg x z ∪ seg z y)

lemma tri.cover : tri x y z = ⋃ v ∈ seg y z, seg x v := by
  rw [tri,convexHull_insert (insert_nonempty _ _),convexHull_pair,convexJoin_singleton_left]

lemma tri.cycle : tri x y z = tri y z x := by
  unfold tri
  congr 1
  ext
  simp
  tauto

lemma tri.need (h : det (y-x) (z-x) ≠ 0) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp [det] at h
  exact h (by ring)

lemma tri.overlap (h : det (y-x) (z-x) ≠ 0) : seg x y ∩ seg x z ⊆ {x} := by
  rintro q ⟨a,b⟩
  by_contra no
  have eq := (sameDir a no).symm.trans (sameDir b no)
  have k : det (sight x y) (sight x z) = 0 := by
    change det (unitDir _) (unitDir _) = 0
    rw [eq,det_self]
  apply h
  rw [← sight.radial y x,← sight.radial z x,det_smul_left,det_smul_right,k,mul_zero,mul_zero]

lemma tri.turn (x y z : Plane) : det (z-y) (x-y) = det (y-x) (z-x) := by
  simp [det]
  ring

lemma tri.trace (x y z : Plane) : PolySet (triEdges x y z) :=
  PolySet.union (PTrace.segment _ _) (PolySet.union (PTrace.segment _ _) (PTrace.segment _ _))

lemma tri.inside : triEdges x y z ⊆ tri x y z := by
  have h : Convex ℝ (tri x y z) := convex_convexHull ..
  have a : x ∈ tri x y z := subset_convexHull ℝ _ (by simp)
  have b : y ∈ tri x y z := subset_convexHull ℝ _ (by simp)
  have c : z ∈ tri x y z := subset_convexHull ℝ _ (by simp)
  exact union_subset (h.segment_subset a b) (union_subset (h.segment_subset a c)
    (h.segment_subset c b))

lemma straightArm (h : x ≠ y) : Arm x y (seg x y) :=
  (PlaneArc.iff.mpr (Schoenflies.isArcBetween_segment h)).lift

lemma tri.jordan (h : det (y-x) (z-x) ≠ 0) :
    Jordan (OnePoint.some '' triEdges x y z) := by
  obtain ⟨xy,xz,yz⟩ := tri.need h
  have turn' : det (z-y) (x-y) ≠ 0 := by rwa [tri.turn x]
  have turn'' : det (x-z) (y-z) ≠ 0 := by rwa [tri.turn y]
  have yz' : seg z y ∩ seg x y ⊆ {y} := by
    rw [seg,seg,segment_symm ℝ z y,segment_symm ℝ x y]
    exact tri.overlap turn'
  have xz' : seg x z ∩ seg z y ⊆ {z} := by
    rw [seg,segment_symm]
    exact tri.overlap turn''
  have meet : seg x y ∩ (seg x z ∪ seg z y) = {x,y} := by
    rw [inter_union_distrib_left]
    refine Subset.antisymm ?_ (insert_subset (.inl ⟨left_mem_segment ..,left_mem_segment ..⟩)
      (singleton_subset_iff.mpr (.inr ⟨right_mem_segment ..,right_mem_segment ..⟩)))
    rintro p (hp|hp)
    · exact .inl (tri.overlap h hp)
    exact .inr (yz' ⟨hp.2,hp.1⟩)
  have missing := PTrace.omit (tri.trace x y z)
  rw [triEdges,image_union] at missing ⊢
  apply (straightArm xy).join _ _ missing
  · rw [image_union]
    apply (straightArm xz).concatenate (straightArm yz.symm)
    · intro u hu hv
      have m : u ∈ OnePoint.some '' (seg x z ∩ seg z y) :=
        (image_inter OnePoint.coe_injective).ge ⟨hu,hv⟩
      simpa using image_mono (f := (OnePoint.some : Plane → Sphere)) xz' m
    rw [← image_union]
    obtain ⟨p,hp⟩ := missing
    exact ⟨p,fun h ↦ hp (.inr h)⟩
  rw [← image_inter OnePoint.coe_injective,meet,image_pair]

lemma triangleDisk (h : det (y-x) (z-x) ≠ 0) :
    ∃ U, Jordan (OnePoint.some '' triEdges x y z) ∧
      Region (OnePoint.some '' triEdges x y z)ᶜ U ∧ closure U ⊆ OnePoint.some '' tri x y z := by
  have j := tri.jordan h
  obtain ⟨U,u,sub⟩ := convexDisk (convex_convexHull ..) tri.inside x
    (subset_convexHull ℝ _ (by simp)) j
  exact ⟨U,j,u,sub⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
