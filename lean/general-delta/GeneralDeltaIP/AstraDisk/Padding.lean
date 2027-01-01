import GeneralDeltaIP.AstraDisk.Tip

/-! # Turning arbitrary arcs of the closed unit disk into proper crosscuts -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Metric
open scoped Classical OnePoint

namespace Village

variable {x y z w : Sphere} {A B C D U W : Set Sphere} {p q : Plane} {r : ℝ}

def ribbon (x y : Sphere) (A : Set Sphere) := stub x ∪ shrink '' A ∪ stub y

lemma ribbon_inside (m : x ∈ equator) (n : y ∈ equator) (s : A ⊆ closure south) :
    ribbon x y A \ {x,y} ⊆ south := by
  rintro z ⟨(l|⟨u,k,rfl⟩)|l,ne⟩
  · exact stub_south m l (fun e ↦ ne (.inl e))
  · exact shrink_south (s k)
  exact stub_south n l (fun e ↦ ne (.inr e))

lemma ribbon_arc (h : Arc x y A) (m : x ∈ equator) (n : y ∈ equator)
    (s : A ⊆ closure south) : Arc x y (ribbon x y A) := by
  have outside : ∃ z, z ∉ ribbon x y A := by
    refine ⟨∞,fun k ↦ ?_⟩
    have l : (∞ : Sphere) ∈ closure south := by
      by_cases b : (∞ : Sphere) ∈ ({x,y} : Set Sphere)
      · exact s (h.ends b)
      exact subset_closure (ribbon_inside m n s ⟨k,b⟩)
    rw [closure_south] at l
    simp at l
  have r := h.image shrink.continuous shrink.injective
  have t : Arc x (shrink y) (stub x ∪ shrink '' A) := by
    refine (stub_arc m).concatenate r ?_ ?_
    · rintro _ l ⟨u,k,rfl⟩
      exact congrArg _ (stub_hits m (s k) l)
    obtain ⟨z,k⟩ := outside
    exact ⟨z,fun l ↦ k (.inl l)⟩
  refine t.concatenate (stub_arc n).reverse ?_ outside
  rintro z (l|⟨u,k,rfl⟩) p
  · exact (h.ne (stub_disjoint m n l p)).elim
  exact congrArg _ (stub_hits n (s k) p)

def padded (A : Set Sphere) := shrink '' A ∪ ⋃ x ∈ A ∩ equator, stub x

lemma ribbon_sub (h : Arc x y A) (m : x ∈ equator) (n : y ∈ equator) :
    ribbon x y A ⊆ padded A := by
  rintro z ((k|k)|k)
  · exact .inr (mem_iUnion₂.mpr ⟨_,⟨h.left,m⟩,k⟩)
  · exact .inl k
  exact .inr (mem_iUnion₂.mpr ⟨_,⟨h.right,n⟩,k⟩)

lemma padded_off (s : A ⊆ closure south) (t : B ⊆ closure south) (d : Disjoint A B) :
    Disjoint (padded A) (padded B) := by
  apply disjoint_left.mpr
  rintro z (⟨x,k,rfl⟩|l) m
  · rcases m with ⟨y,h,e⟩|m
    · exact disjoint_left.mp d k ((shrink.injective e) ▸ h)
    obtain ⟨y,⟨h,n⟩,w⟩ := mem_iUnion₂.mp m
    exact disjoint_left.mp d (stub_hits n (s k) w ▸ k) h
  obtain ⟨x,⟨k,n⟩,p⟩ := mem_iUnion₂.mp l
  rcases m with ⟨y,h,rfl⟩|m
  · exact disjoint_left.mp d k (stub_hits n (t h) p ▸ h)
  obtain ⟨y,⟨h,o⟩,q⟩ := mem_iUnion₂.mp m
  exact disjoint_left.mp d (stub_disjoint n o p q ▸ k) h

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
