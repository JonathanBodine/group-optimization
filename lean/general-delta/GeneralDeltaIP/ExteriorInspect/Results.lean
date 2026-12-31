import GeneralDeltaChallenges.ExteriorInspect
import GeneralDeltaIP.ExteriorCommute.Results
import GeneralDeltaIP.ExteriorGroup.Results
import GeneralDeltaIP.ExteriorObserve.Results
import GeneralDeltaIP.ExteriorVertex.Results
import GeneralDeltaIP.CyclicOrder.Results

/-! # Observing a table after identifying boundary vertices -/

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Relations PairRepair Transport CyclicTest Binary Matrix

/-- Vertex identification sums the coefficients over each fiber. -/
theorem restrictTable : RestrictTable := by
  intro M N J _ _ _ f p
  ext z
  let r := Replication.read (ZMod 2) p
  have read : boundaryMap J r z = Sum.elim (phys J N z) (r (marks J N z)) := by
    funext i
    cases i <;> rfl
  change boundaryMap J r z ∈ table f ↔ _
  have right := tableSpec (push p ∘ f) (phys J N z) (marks J N z)
  rw [expand] at right
  rw [read,tableSpec,right]
  exact forall_congr' fun j ↦ by rw [Function.comp_apply,pushDot]

/-- In cyclic difference coordinates the pushed coefficients are exactly
the derivatives of the retained columns. -/
theorem restrictRim : RestrictRim := by
  intro J _ m n u p f grp
  rw [rim,restrictTable,rim]
  apply congrArg table
  funext j
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero
  intro x
  change (push p (derivative n (f j)) - derivative m (readCols u (f j))) ⬝ᵥ x = 0
  rw [sub_dotProduct,pushDot,(cyclicReading n).2.1,(cyclicReading m).2.1,
    readTable u p grp,sub_self]

theorem inspectRim : InspectRim := by
  intro E J _ _ m n T W H D v q u p coord rowsV sub grp
  rw [commute,observation _ _ _ _ _ _ coord.2.2 rowsV sub,← restrictRim u p _ grp]
  rfl

theorem inspectLevel : InspectLevel := by
  intro E J M N _ _ _ _ T W H D v q p eq rowsV sub
  rw [commute,observation _ _ _ _ _ _ eq rowsV sub,restrictTable]

end GroupOptimization.GeneralDeltaIP.Exterior
