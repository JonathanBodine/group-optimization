import GeneralDeltaChallenges.TrackLiftPaint
import GeneralDeltaIP.TrackPull.Results
import GeneralDeltaIP.TrackLift.Results

/-! # Pulling a strip coloring back over subdivided edges -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Subdivision

/-- Only the selected step can have distinct images, and it retains the
orientation of the original edge. -/
theorem pullEdges : PullEdges := by
  rintro E V a z D c ⟨i,j⟩
  have left : pull a z D c (source a D ⟨i,j⟩) = if j ≤ c i then a i else z i := by
    cases j using Fin.cases <;> simp [source,pull,Fin.le_def]
  have right : pull a z D c (target z D ⟨i,j⟩) = if j < c i then a i else z i := by
    cases j using Fin.lastCases with
    | last => simp [target,pull,not_lt_of_ge (Fin.le_last (c i))]
    | cast j => simp [target,pull,Fin.lt_def]
  dsimp only
  rw [left,right]
  rcases lt_trichotomy j (c i) with lt | eq | gt
  · exact .inl ((ite_eq_left lt.le).trans (ite_eq_left lt).symm)
  · exact .inr ⟨ite_eq_left eq.le,ite_eq_right eq.ge.not_gt⟩
  exact .inl ((ite_eq_right gt.not_ge).trans (ite_eq_right gt.le.not_gt).symm)

theorem pullPaint : PullPaint := by
  intro E V J a z D c S t paint
  have collapse := pullCollapse a z D c
  obtain ⟨tied,bridge⟩ := liftParts _ _ _ _ _ collapse
  refine ⟨?_,fun i ↦ tied _ (paint.tied i),fun i ↦ bridge _ _ (paint.attach i),
    fun i ↦ bridge _ _ (paint.pairs i),?_,?_⟩
  · intro i
    obtain ⟨v,hv⟩ := paint.used i
    exact ⟨Sum.inl v,hv⟩
  · intro e h k
    simp only [Set.mem_preimage,Function.comp_apply] at h k ⊢
    rcases pullEdges a z D c e with eq | ⟨left,right⟩
    · exact (k (eq ▸ h)).elim
    rw [left] at h ⊢
    rw [right] at k
    exact paint.outside e.1 h k
  intro e h k
  simp only [Set.mem_preimage,Function.comp_apply] at h k ⊢
  rcases pullEdges a z D c e with eq | ⟨left,right⟩
  · exact (k (eq.symm ▸ h)).elim
  rw [right] at h ⊢
  rw [left] at k
  exact paint.back e.1 h k

end GroupOptimization.GeneralDeltaIP.Tracks
