import GeneralDeltaChallenges.MarkOrder
import GroupOptimization.Elementary.Ramsey

namespace GroupOptimization.GeneralDeltaIP.Mark

/-- Color each pair of triples by all nine cross-comparisons. -/
theorem selectOrder : SelectOrder := by
  intro p
  obtain ⟨size,ramsey⟩ := Elementary.comparison 3 p 3
  refine ⟨_,size,fun f ↦ ?_⟩
  obtain ⟨q,pattern,same⟩ := ramsey fun i j a b ↦ compare (f i a) (f j b)
  refine ⟨q,q.strictMono,fun i j k l hij hkl a b ↦ ?_⟩
  have eq := congrFun (congrFun ((same i j hij).trans (same k l hkl).symm) a) b
  simpa only [Function.comp_apply, compare_lt_iff_lt] using congrArg (· = Ordering.lt) eq |>.to_iff

end GroupOptimization.GeneralDeltaIP.Mark
