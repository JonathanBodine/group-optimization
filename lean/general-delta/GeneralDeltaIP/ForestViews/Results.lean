import GeneralDeltaChallenges.ForestStitch
import GeneralDeltaIP.ForestForm.Results
import GeneralDeltaIP.ForestPick.Results
import GeneralDeltaIP.ForestComplete.Active
import GeneralDeltaIP.ForestLocal.Basic
import GeneralDeltaIP.ForestPivots.Results

/-! # A common pivot set for the three computed views -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open ForestLift Binary
open scoped Classical

theorem views_ok : Views := by
  intro N m d k b a z L cap close A X trial T P h
  obtain ⟨B,sel⟩ := pick a z A T P h
  have given := local_basis cap close trial h B sel.2.1
  have good (i : View) :=
    makeForm a z A T P h B sel (X i.castSucc) (trial.signs i.castSucc)
  have w : FitsTable (views a z A X T P) P := by
    refine ⟨fun i ↦ (good i).1.1,fun e i ↦ (good i).1.2.1 e,
      fun e i ↦ (good i).1.2.2 e,h.seen,?_⟩
    intro e he
    by_cases both : a e ∈ live T ∧ z e ∈ live T
    · exact Or.inl (h.full e he both.1 both.2)
    exact Or.inr (funext fun i ↦ ((good i).2.1 ⟨e,he⟩).resolve_left both)
  refine ⟨w,Set.range B.atEdge,?_⟩
  exact common_of_pivots pivotRank (w.chart T) B (project L P)
    (fun i e t ↦ X i.castSucc t e.val) given
    (fun i ↦ (good i).2.2.1) (fun i ↦ (good i).2.2.2)

end GroupOptimization.GeneralDeltaIP.ForestCode
