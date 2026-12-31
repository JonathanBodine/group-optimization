import GeneralDeltaChallenges.Scenery

/-! # Reading the physical labels and boundary potentials of a scene -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Relations PairRepair Function

theorem viewSpec : ViewSpec := by
  intro E V F M G A i p u y
  constructor
  · rintro ⟨⟨x,z⟩,eq⟩
    exact ⟨x,z.val,z.property,funext fun j ↦ congrFun eq (.inl j),
      funext fun j ↦ congrFun eq (.inr j)⟩
  rintro ⟨x,z,hz,rfl,rfl⟩
  exact ⟨(x,⟨z,hz⟩),rfl⟩

theorem totalSpec : TotalSpec := by
  intro E V G u
  constructor
  · rintro ⟨_,⟨⟨x,z⟩,rfl⟩,eq⟩
    exact ⟨x,z.val,z.property,eq⟩
  rintro ⟨x,z,hz,rfl⟩
  exact ⟨_,⟨(x,⟨z,hz⟩),rfl⟩,rfl⟩

theorem viewInputs : ViewInputs := by
  intro E V F M G A i p
  constructor
  · refine (viewSpec G A i p 0 1).mpr ⟨1,0,G.hidden.zero_mem,?_,rfl⟩
    have off : G.extra 1 = 0 := G.outside 1 1 (fun _ _ ↦ rfl)
    funext j
    have two : (1 : ZMod 2) + 1 = 0 := by decide
    simp [wave,off,two]
  intro inj
  apply top_unique
  intro y _
  exact ⟨_,⟨(extend p y 0,0),rfl⟩,funext fun j ↦ inj.extend_apply y 0 j⟩

end GroupOptimization.GeneralDeltaIP.Scenery
