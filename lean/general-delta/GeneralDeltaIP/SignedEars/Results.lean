import GeneralDeltaIP.SignedEars.Basic

/-! # Testing path closure on ears -/

namespace GroupOptimization.GeneralDeltaIP.Signed

variable {V : Type} {G : Net V} {B D : Set V}

/-- Split at an internal vertex of the old set until only ears remain. -/
private theorem inside
    (test : ∀ u v a T, Ear G B u v a T → T ⊆ D → T ⊆ B)
    {x y : V} {b : ZMod 2} {S : Set V}
    (hx : x ∈ B) (hy : y ∈ B) (p : Path G x y b S) (sub : S ⊆ D) : S ⊆ B := by
  by_cases same : x = y
  · rw [(p.same same).2]
    exact Set.singleton_subset_iff.mpr hx
  by_cases ends : S ∩ B ⊆ {x,y}
  · exact test _ _ _ _ ⟨p,hx,hy,same,ends⟩ sub
  obtain ⟨z,⟨hz,hb⟩,other⟩ := Set.not_subset.mp ends
  obtain ⟨_,_,L,R,left,right,union,meet,_⟩ := p.split hz
  have smallL : L ⊂ S := by
    refine ⟨Set.subset_union_left.trans_eq union,fun h ↦ ?_⟩
    have eq : y = z := show y ∈ ({z} : Set V) from meet ▸
      (show y ∈ L ∩ R from ⟨h p.right,right.right⟩)
    exact other (.inr eq.symm)
  have smallR : R ⊂ S := by
    refine ⟨Set.subset_union_right.trans_eq union,fun h ↦ ?_⟩
    have eq : x = z := show x ∈ ({z} : Set V) from meet ▸
      (show x ∈ L ∩ R from ⟨left.left,h p.left⟩)
    exact other (.inl eq.symm)
  rw [← union]
  exact Set.union_subset (inside test hx hb left (smallL.1.trans sub))
    (inside test hb hy right (smallR.1.trans sub))
termination_by S.ncard
decreasing_by
  · exact Set.ncard_lt_ncard smallL p.finite
  · exact Set.ncard_lt_ncard smallR p.finite

theorem earCriterion : EarCriterion := by
  intro V G D B
  constructor
  · rintro closed x y b S ⟨p,hx,hy,_,_⟩
    exact closed x hx y hy b S p
  exact fun test _ hx _ hy _ _ ↦ inside test hx hy

end GroupOptimization.GeneralDeltaIP.Signed
