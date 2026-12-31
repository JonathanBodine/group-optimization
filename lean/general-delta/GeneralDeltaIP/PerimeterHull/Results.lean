import GeneralDeltaChallenges.PerimeterFill
import GeneralDeltaIP.PerimeterHue.Results

/-! # The core rectangle and the attached end row of each strip -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

theorem hull : Hull := by
  intro E V J a z N A s t f u c sheet sched i
  obtain ⟨_,_,lo,len,hi,_⟩ := lengths N u sched i
  have wide := sheet.wide
  refine ⟨?_,sheet.rect 1 A _ _ le_rfl wide (by omega) lo len hi,?_⟩
  · obtain ⟨v,hv,ht⟩ := sheet.full 2 (start u i) le_rfl (by omega) lo (by omega)
    exact ⟨v,by unfold base box; simp only [Set.mem_ofPred_eq]; omega⟩
  rintro v ⟨_,sv,tv⟩
  exact ⟨show s v ≤ A+4 by omega,(hueEq N A u c s t sched v i).mpr ⟨sv,.inl tv⟩⟩

/-- Every vertex of the end row assigned to this strip takes the same
potential as a vertex in its core rectangle. -/
theorem pairTie : PairTie := by
  intro E V J a z N A s t f u c sheet sched cut i w flat
  obtain ⟨⟨p,hp⟩,tied,sub⟩ := hull a z N A s t f u c sheet sched i
  have core := tied w (fun e h k ↦ flat e (sub h) (sub k)) p hp
  have same (v : V) (eq : hue A u c s t v = some i) : w p = w v := by
    obtain ⟨small,hit⟩ := (hueEq N A u c s t sched v i).mp eq
    rcases hit with body | ⟨atEnd,ne⟩
    · exact core v ⟨(sheet.bounds v).1,small,body⟩
    have take := exitRow a z N A s t f u c sheet sched i (cut i) v small atEnd w
    rw [eq] at take
    obtain ⟨y,_,value,sy,ty⟩ := take flat
    have bit : c i (s v) = !i.2 := by
      revert ne
      cases c i (s v) <;> cases i.2 <;> simp
    rw [bit] at ty
    obtain ⟨_,_,_,_,_,_,next,_⟩ := lengths N u sched i
    exact (core y ⟨(sheet.bounds y).1,sy,ty.symm ▸ next⟩).trans value.symm
  exact fun v hv y hy ↦ (same v hv.2).symm.trans (same y hy.2)

end GroupOptimization.GeneralDeltaIP.Perimeter
