import GeneralDeltaIP.AstraDisk.Exit

/-! # A disk around a drawn star meets the remaining graph only at the leaves -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

lemma starDisk {I : Type} [Finite I] (x : Plane) (A : Set Plane) (p : PolySet A)
    (off : x ∉ A) (y : I → Plane) (J : I → Set Plane)
    (arms : ∀ i, PolySet (J i) ∧ Arm x (y i) (J i) ∧ J i ∩ A = {y i})
    (dis : ∀ i j, i ≠ j → J i ∩ J j ⊆ {x}) :
    ∃ U, PDomain U ∧ lip U ∩ A = range y := by
  obtain ⟨U,h,m,sub⟩ := smallDisk p.compact.isClosed.isOpen_compl off
  have empty : Disjoint (shade U) A := Set.disjoint_left.mpr fun z hz ↦
    OnePoint.coe_injective.mem_set_image.mp (sub hz)
  have cut : ∀ i, ∃ z ∈ lip U, ∃ T ⊆ J i, PolySet T ∧ Arm z (y i) T ∧
      T ∩ shade U = {z} ∧ x ∉ T := by
    intro i
    obtain ⟨j,a,eq⟩ := arms i
    exact a.tail j h m (Set.disjoint_right.mp empty (eq.ge rfl).2)
  choose z hz T t using cut
  have part : ∀ i, PolySet (T i) ∧ Arm (z i) (y i) (T i) ∧
      T i ∩ shade U = {z i} ∧ T i ∩ A = {y i} := by
    intro i
    obtain ⟨s,q,b,eq,_⟩ := t i
    have a := (arms i).2.2
    exact ⟨q,b,eq,Subset.antisymm ((inter_subset_inter_left _ s).trans a.le)
      (singleton_subset_iff.mpr ⟨Arm.right b,(a.ge rfl).2⟩)⟩
  have pair : ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro w wi wj
    have e : w = x := dis i j ne ⟨(t i).1 wi,(t j).1 wj⟩
    exact (t i).2.2.2.2 (e ▸ wi)
  have eq := Set.disjoint_iff_inter_eq_empty.mp empty
  obtain ⟨V,v,_,_,_,hit,rim⟩ := thickenPaths _ h _ p (by rw [eq]; exact empty_subset _)
    T z y part pair univ isOpen_univ (subset_univ _) (fun _ ↦ subset_univ _)
  rw [eq,empty_union] at hit
  refine ⟨V,v,Subset.antisymm ((inter_subset_inter_left _ lip_sub).trans hit.le) ?_⟩
  exact hit.ge.trans (subset_inter rim inter_subset_right)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
