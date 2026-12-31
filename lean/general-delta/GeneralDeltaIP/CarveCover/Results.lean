import GeneralDeltaChallenges.Carve

/-! # The vertex color away from a separating loop -/

namespace GroupOptimization.GeneralDeltaIP.Carve

open Angular

theorem cover : Cover := by
  intro E V F m n a b H p c d q y e t around loop color
  have same (v) (off : v ∉ Set.range y) (i) (hi : i ∈ H) (touch : incident a b v i) :
      t (c i) = t (d i) := by
    by_contra ne
    obtain ⟨j,rfl⟩ := (color.cross i hi).mp ne
    apply off
    rcases loop.join j with ⟨l,r⟩ | ⟨l,r⟩ <;>
      exact touch.elim (fun h ↦ ⟨_,l.symm.trans h⟩) (fun h ↦ ⟨_,r.symm.trans h⟩)
  choose! f edges rim using fun v hv ↦ around v t (same v hv)
  refine ⟨f,?_,edges,?_⟩
  · rintro _ ⟨i,rfl⟩ off
    exact (rim _ off i (Or.inl rfl)).symm.trans (congrFun color.base i)
  intro S tied dis
  apply tied f
  rintro v hv w hw ⟨i,hi,join⟩
  have touch : incident a b v i ∧ incident a b w i := by
    rcases join with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨Or.inl l,Or.inr r⟩
    exact ⟨Or.inr r,Or.inl l⟩
  exact (edges v (Set.disjoint_left.mp dis hv) i hi touch.1).1.symm.trans
    (edges w (Set.disjoint_left.mp dis hw) i hi touch.2).1

end GroupOptimization.GeneralDeltaIP.Carve
