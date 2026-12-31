import GeneralDeltaChallenges.MatesLift
import GeneralDeltaIP.MatesBase.Results

/-! # Extending the primary order to both ends of every pair -/

namespace GroupOptimization.GeneralDeltaIP.Mates

theorem fullOrder : FullOrder := by
  intro n m b M N B D g lift u v lt
  have key (i) : B.key i = D.key (g i) := congrArg Prod.fst (lift.color i)
  have sign : B.sign (B.key v) = D.sign (D.key (g v)) :=
    congrArg (fun t ↦ t.2.2) (lift.color v)
  by_contra! rev
  have back : D.key (g v) ≤ D.key (g u) := by
    rcases rev.lt_or_eq with h | h
    · exact D.mono _ _ h
    exact le_of_eq (congrArg D.key (coordinates.1 h))
  have eq : B.key u = B.key v := by
    rw [← key, ← key] at back
    exact le_antisymm (B.mono _ _ lt) back
  have equiv := (B.same u v eq).2
  by_cases prim : primary M u
  · exact rev.not_gt (lift.monotoneOnFirst u v prim (equiv.mp prim) lt)
  have pu := ((firstSide M).1 u).mpr prim
  have pv := ((firstSide M).1 v).mpr (mt equiv.mpr prim)
  have forward : oriented (D.sign (D.key (g v))) (index (N.mate (g u)))
      (index (N.mate (g v))) := by
    rw [← lift.respect, ← lift.respect, ← sign, ← eq]
    have h := B.order u v eq lt
    cases hsign : B.sign (B.key u) <;> rw [hsign] at h
    · exact lift.monotoneOnFirst _ _ pv pu h
    · exact lift.monotoneOnFirst _ _ pu pv h
  rcases rev.lt_or_eq with h | h
  · have same : D.key (g v) = D.key (g u) := by rw [← key, ← key, eq]
    have reverse := D.order _ _ same h
    unfold oriented at forward reverse
    split at forward <;> split at reverse <;> first | contradiction | omega
  · rw [coordinates.1 h] at forward
    unfold oriented at forward
    split at forward <;> exact lt_irrefl _ forward

end GroupOptimization.GeneralDeltaIP.Mates
