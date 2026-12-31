import GeneralDeltaChallenges.AngularSeparate
import GeneralDeltaIP.AngularBridge.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # Excluding other tracks and propagating zero face values -/

namespace GroupOptimization.GeneralDeltaIP.Angular

open PairRepair

theorem avoid : Avoid := by
  intro E V F m a b c d q P i f R C sector bridge
  have edge (x) (hx : x ∈ C) : ∃ e ∈ cutOut a b c d f R, incident a b x e := by
    rcases bridgeEdge bridge hx with ⟨e,he,h⟩ | ⟨e,he,h⟩
    · exact ⟨e,he,.inl h⟩
    exact ⟨e,he,.inr h⟩
  constructor
  · intro x hx
    obtain ⟨e,he,rfl|rfl⟩ := edge x hx
    · exact he.1.1
    exact he.1.2
  intro j ne
  by_cases next : after m i = j
  · exact next ▸ bridge.stop
  apply Set.disjoint_left.mpr
  intro x hx hp
  obtain ⟨e,he,touch⟩ := edge x hx
  exact one_ne_zero (he.2.1.symm.trans (sector.dark j ⟨ne,next⟩ x hp e touch).1)

theorem propagate : Propagate := by
  rintro E V F _ _ _ m n a b p y c d q r atlas P i f sector Z A tied left right ⟨x,hx,start⟩
  have same (v) (hv : v ∈ A) (e) (touch : incident a b v e) : f (c e) = f (d e) := by
    by_contra ne
    rcases sector.change e ne with h | h
    · apply Set.disjoint_left.mp left hv
      rcases touch with rfl | rfl
      · exact h.1
      exact h.2
    apply Set.disjoint_left.mp right hv
    rcases touch with rfl | rfl
    · exact h.1
    exact h.2
  refine fun v hv ↦ tied.closed {u | uniform a b c d u f 0} hx start ?_ hv
  rintro u _ (zero : uniform a b c d u f 0) v hv ⟨e,_,link⟩
  have touch : incident a b u e ∧ incident a b v e := by
    rcases link with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨.inl l,.inr r⟩
    exact ⟨.inr r,.inl l⟩
  obtain ⟨z,value,_⟩ := atlas.fan v f (same v hv)
  have eq := (value e touch.2).1.symm.trans (zero e touch.1).1
  exact eq ▸ value

theorem distinct : Distinct := by
  intro m size i
  have step (t : Fin (m+1)) : (after m t).val = t.val + 1 ∨
      (t.val = m ∧ (after m t).val = 0) := by
    cases t using Fin.lastCases <;> simp [after]
  have si := step i
  constructor
  · omega
  intro j ne
  have sj := step j
  unfold off
  omega

end GroupOptimization.GeneralDeltaIP.Angular
