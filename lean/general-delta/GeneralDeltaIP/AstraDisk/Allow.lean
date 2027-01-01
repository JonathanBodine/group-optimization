import GeneralDeltaIP.AstraDisk.Triangle

/-! # Choose a neighboring radius making a convex empty angle -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

def Allows (D : Set Plane) (d w : Plane) :=
  (0 < det d w ∧ Disjoint D (arcCCW d w)) ∨ (0 < det w d ∧ Disjoint D (arcCCW w d))

lemma Allows.detNe (a : Allows D d w) : det d w ≠ 0 := by
  rcases a with a|a
  · exact a.1.ne'
  rw [det_comm]
  exact neg_ne_zero.mpr a.1.ne'

lemma Allows.symm (a : Allows D d w) : Allows D w d := Or.symm a

lemma sectorChoice (fin : D.Finite) (hd : ∀ d ∈ D, IsDirection d) (many : D.Nontrivial)
    (hw : IsDirection w) (off : w ∉ D) :
    ∃ d ∈ D, Allows D d w := by
  obtain ⟨u,v,h,m⟩ := exists_isSectorPair fin hd many hw.ne_zero (by rwa [dir_self hw])
  have left : Disjoint D (arcCCW u w) :=
    Set.disjoint_left.mpr fun p hp k ↦ h.2.2.2 p hp (arcCCW_trans k m)
  have right : Disjoint D (arcCCW w v) := by
    apply Set.disjoint_left.mpr
    intro p hp k
    exact h.2.2.2 p hp (mem_arcCCW_rotate.mp (arcCCW_trans (mem_arcCCW_rotate.mpr m)
      (mem_arcCCW_rotate.mpr k)))
  rcases m with ⟨pos,_⟩|⟨pos,_⟩|⟨_,pos⟩
  · exact ⟨u,h.1,.inl ⟨pos,left⟩⟩
  · exact ⟨v,h.2.1,.inr ⟨pos,right⟩⟩
  exact ⟨u,h.1,.inl ⟨pos,left⟩⟩

lemma sight.detNe (h : Allows D (sight x y) (sight x z)) : det (y-x) (z-x) ≠ 0 := by
  intro e
  apply h.detNe
  change det (‖y-x‖⁻¹ • (y-x)) (‖z-x‖⁻¹ • (z-x)) = _
  simp [e]

lemma strictArc {p : Plane} (h : 0 < det (sight x y) (sight x z))
    (m : p ∈ seg y z) (l : p ≠ y) (r : p ≠ z) :
    sight x p ∈ arcCCW (sight x y) (sight x z) := by
  have pos := (sectorPos (sight.inward h) m).2 l
  have pos' := (sectorNeg (sight.positivity h)
    (show p ∈ seg z y by rw [seg,segment_symm]; exact m)).2 r
  exact (dir_mem_arcCCW_iff (ne_zero_right_of_det_ne_zero pos.ne')).mpr (.inl ⟨pos,pos'⟩)

lemma Allows.exclude {p : Plane} (h : Allows D (sight x y) (sight x z)) (off : sight x z ∉ D)
    (m : p ∈ tri x y z) (no : p ∉ seg x y) : sight x p ∉ D := by
  rw [tri.cover] at m
  obtain ⟨q,hq,mem⟩ := mem_iUnion₂.mp m
  have px : p ≠ x := by rintro rfl; exact no (left_mem_segment ..)
  have qy : q ≠ y := by rintro rfl; exact no mem
  rw [show sight x p = sight x q from sameDir mem px]
  by_cases qz : q = z
  · rwa [qz]
  rcases h with ⟨pos,dis⟩|⟨pos,dis⟩
  · exact Set.disjoint_right.mp dis (strictArc pos hq qy qz)
  rw [seg,segment_symm] at hq
  exact Set.disjoint_right.mp dis (strictArc pos hq qz qy)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
