import GeneralDeltaChallenges.CylinderShell

/-! # The grid model of the cylinder retains its outer contacts -/

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open Grid LinkedTest

theorem shellModelOf (gridLinks : GridLinks) (folded : Folded) : ShellModel := by
  intro m
  refine ⟨⟨?_,?_,folded,gridLinks⟩,?_⟩
  · rintro ⟨i,j⟩
    cases i using Fin.cases with
    | zero =>
      obtain ⟨u,hu,_⟩ := gridLinks (m := m) (.inl (0,j))
      exact ⟨u,hu⟩
    | succ i =>
      obtain ⟨_,_,v,hv,_⟩ := gridLinks (m := m) (.inl (i,j))
      exact ⟨v,hv⟩
  · exact fun i j _ hi hj ↦ hi.2.symm.trans hj.2
  · intro i
    have zero (t : Layer m) : clip 0 t = t := by
      rw [clip, Fin.rev_zero, min_eq_right (Fin.le_last t), max_eq_right (Fin.zero_le t)]
    refine ⟨Fin.zero_le _, ?_⟩
    change clamp 0 (boundary i) = boundary i
    rw [clamp,zero,zero]

end GroupOptimization.GeneralDeltaIP.Cylinder
