import GeneralDeltaIP.AstraDisk.Thin

/-! # Place an attachment triangle avoiding a prescribed graph -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

lemma tri.prepare (h : PDomain U) (poly : PolySet A) (ne : x ≠ z)
    (segIn : seg x z ∩ shade U = {x}) (contacts : seg x z ∩ A ⊆ {x,z})
    (openN : IsOpen B) (inc : seg x z ⊆ B)
    (hd : d ∈ directions (lip U) x) (miss : d ∉ directions A x)
    (ang : Allows (directions (lip U ∪ A) x) d (sight x z)) :
    ∃ y, det (y-x) (z-x) ≠ 0 ∧ seg x y ⊆ lip U ∧
      tri x y z ∩ shade U ⊆ seg x y ∧ tri x y z ∩ A ⊆ {x,z} ∧ tri x y z ⊆ B := by
  have outside : z ∉ shade U := fun h ↦ ne.symm (segIn.le ⟨right_mem_segment ..,h⟩)
  have sub : seg x z ∩ (lip U ∪ A) ⊆ {x,z} := by
    rintro u ⟨m,l|a⟩
    · exact .inl (segIn.le ⟨m,lip_sub l⟩)
    exact contacts ⟨m,a⟩
  have p := PolySet.union h.poly poly
  have avoid := thinAvoid p ne sub Subset.rfl (clearEnds ne sub)
  obtain ⟨r,hr⟩ := h.poly.localRadius x
  obtain ⟨s,hs⟩ := poly.localRadius x
  let f := fun t : ℝ ↦ x + t • d
  have cont : Continuous f := by unfold f; fun_prop
  have at0 : Tendsto f (𝓝[>] 0) (𝓝 x) := by
    have he : f 0 = x := by simp [f]
    rw [← he]
    exact cont.continuousAt.continuousWithinAt
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < min r s ∧
      tri x (f t) z ⊆ B ∧
      (Allows (directions (lip U ∪ A) x) (sight x (f t)) (sight x z) →
      tri x (f t) z ∩ (lip U ∪ A) ⊆ seg x (f t) ∪ {z}) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hr.1 hs.1)),
      at0.eventually (tri.near openN inc),at0.eventually avoid] with t pos lt add no
    exact ⟨pos,lt,add,no⟩
  obtain ⟨t,ht,lt,extra,avoid'⟩ := small.exists
  have eq : sight x (f t) = d := by
    unfold f sight
    rw [add_sub_cancel_left]
    exact Schoenflies.dir_smul_of_isDirection hd.1 ht
  have k : Allows (directions (lip U ∪ A) x) (sight x (f t)) (sight x z) := by rwa [eq]
  have pos := sight.detNe k
  have stop := avoid' k
  have base : seg x (f t) ⊆ lip U :=
    ((hr.center (Schoenflies.mem_of_mem_localDirs hd)).mono ht (le_min_iff.mp lt.le).1).radial_subset hd
  refine ⟨f t,pos,base,tri.clear h pos outside ?_,?_,extra⟩
  · intro u m
    rcases stop ⟨m.1,.inl m.2⟩ with b|e
    · exact b
    exact (outside ((mem_singleton_iff.mp e) ▸ lip_sub m.2)).elim
  intro u m
  rcases stop ⟨m.1,.inr m.2⟩ with b|e
  · left
    have le := ((Schoenflies.mem_radial_iff hd.1 ht).mp b).1.trans (le_min_iff.mp lt.le).2
    rcases (hs.2 u le).mp m.2 with ⟨e,_⟩|mem
    · exact e
    by_contra no
    have dir : sight x u = d := (sameDir b no).trans eq
    exact miss (dir ▸ (show sight x u ∈ directions A x from mem))
  exact .inr e

end GroupOptimization.GeneralDeltaIP.Astra.Disk
