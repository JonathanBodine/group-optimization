import GeneralDeltaIP.MarkArms.Paths

/-! # Disjoint arms with at most one terminal in the designated set -/

namespace GroupOptimization.GeneralDeltaIP.Mark

theorem arms : Arms := by
  intro ι V I _ _ G E B T H s inj dis away escape
  obtain ⟨P,ends,apart⟩ := Routing.indexed inj away escape
  choose y A h using fun i ↦ Routing.path dis (P i)
    (Set.disjoint_left.mp away (Set.mem_range_self i)) (ends i).1 (ends i).2
  refine ⟨y,A,fun i ↦ ⟨(h i).arm,(h i).safe,(h i).end_mem,(h i).only⟩,?_,?_⟩
  · exact fun i j ne ↦ Set.disjoint_left.mpr fun v hi hj ↦
      apart ne ((h i).used v hi) ((h j).used v hj)
  exact fun i j hi hj ↦ by_contra fun ne ↦ apart ne ((h i).hub hi) ((h j).hub hj)

end GroupOptimization.GeneralDeltaIP.Mark
