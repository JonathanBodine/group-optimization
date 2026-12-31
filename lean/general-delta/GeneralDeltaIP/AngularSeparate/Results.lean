import GeneralDeltaChallenges.AngularSeparate
import GeneralDeltaIP.AngularBridge.Results

/-! # Distinct sectors have disjoint bridges -/

namespace GroupOptimization.GeneralDeltaIP.Angular

open PairRepair

theorem separateOf (avoid : Avoid) (propagate : Propagate) (distinct : Distinct) :
    Separate := by
  intro E V F _ _ _ m n a b p y c d q r atlas size P apart R C D i j f g ne si sj ci dj
  have away := (avoid si ci).2
  apply Set.disjoint_left.mpr
  intro x xc xd
  have dark : uniform a b c d x g 0 := by
    rcases (distinct size i).2 j ne with left | right
    · obtain ⟨z,zi,zc⟩ := ci.start
      exact propagate atlas sj ci.tied (away j ne) (away _ left.2.symm)
        ⟨z,zc,sj.dark i left z zi⟩ x xc
    obtain ⟨_,_,z,zi,_,tail⟩ := ci.last
    have dis (k) (hk : k ≠ after m i) : Disjoint (insert z (C \ P i)) (P k) := by
      apply Set.disjoint_left.mpr
      rintro w (rfl | hw) wk
      · exact Set.disjoint_left.mp (apart hk) wk zi
      by_cases eq : i = k
      · exact hw.2 (eq.symm ▸ wk)
      exact Set.disjoint_left.mp (away k eq) hw.1 wk
    have miss := Set.disjoint_left.mp ((avoid sj dj).2 i ne.symm) xd
    exact propagate atlas sj tail (dis j right.1) (dis _ right.2)
      ⟨z,Set.mem_insert _ _,sj.dark _ right z zi⟩ x (Set.mem_insert_of_mem _ ⟨xc,miss⟩)
  have lit : ∃ e, incident a b x e ∧ g (c e) = 1 := by
    rcases bridgeEdge dj xd with ⟨e,he,h⟩ | ⟨e,he,h⟩
    · exact ⟨e,Or.inl h,he.2.1⟩
    exact ⟨e,Or.inr h,he.2.1⟩
  obtain ⟨e,inc,one⟩ := lit
  exact zero_ne_one ((dark e inc).1.symm.trans one)

end GroupOptimization.GeneralDeltaIP.Angular
