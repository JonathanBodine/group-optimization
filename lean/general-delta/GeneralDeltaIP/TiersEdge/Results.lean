import GeneralDeltaChallenges.TiersEdge
import GeneralDeltaIP.CarveAttach.Results

/-! # The two edge sets of a page form a scene division -/

namespace GroupOptimization.GeneralDeltaIP.Tiers

open Carve

theorem divide : Divide := by
  intro E V F m n a b H p c d q y e t A page S
  obtain ⟨touch,ends,_⟩ := attach page.row page.col page.reg
  refine ⟨⟨Set.union_subset (fun _ h ↦ h.1) page.row.sub,
    touch.trans Set.subset_union_left,Set.union_subset ends ?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨page.row.sub (Set.mem_range_self i),?_⟩
    rcases page.row.join i with ⟨l,r⟩ | ⟨l,r⟩ <;>
      rw [l,r] <;> exact ⟨Or.inr (Set.mem_range_self _),Or.inr (Set.mem_range_self _)⟩
  ext i
  constructor
  · rintro ⟨hi,out⟩
    have eq : t (c i) = t (d i) := by
      by_contra ne
      exact out (Or.inr ((page.col.cross i hi).mp ne))
    have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases bit (t (c i)) with zero | one
    · exact ⟨hi,zero,eq.symm.trans zero⟩
    exact (out (Or.inl ⟨hi,one,eq.symm.trans one⟩)).elim
  rintro ⟨hi,l,r⟩
  refine ⟨hi,?_⟩
  rintro (one|hit)
  · exact zero_ne_one (l.symm.trans one.2.1)
  exact (page.col.cross i hi).mpr hit (l.trans r.symm)

theorem border : Border := by
  intro E V F m n G p c d q y e t A page rim
  obtain ⟨sub,touch,ends⟩ := (divide page).1
  refine ⟨sub,page.row.points,fun i h ↦ h (Or.inr (Set.mem_range_self i)),?_,?_,?_⟩
  · intro v hv
    exact Or.inl (fun h ↦ h.elim (Set.disjoint_left.mp page.base (rim hv))
      (Set.disjoint_left.mp page.sep (rim hv)))
  · intro i hi
    exact ⟨fun h ↦ h (ends hi).2.1,fun h ↦ h (ends hi).2.2⟩
  rintro i ⟨hi,out⟩
  have off (v : V) (avoid : v ∉ A) : v ∈ (closed y A)ᶜ ∪ Set.range y := by
    by_cases hv : v ∈ Set.range y
    · exact Or.inr hv
    exact Or.inl (fun h ↦ h.elim avoid hv)
  exact ⟨off _ (fun h ↦ out (touch ⟨hi,Or.inl h⟩)),off _ (fun h ↦ out (touch ⟨hi,Or.inr h⟩))⟩

end GroupOptimization.GeneralDeltaIP.Tiers
