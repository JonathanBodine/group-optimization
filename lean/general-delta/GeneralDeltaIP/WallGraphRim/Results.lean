import GeneralDeltaChallenges.WallGraphRim
import GeneralDeltaIP.TrackWall.Results

/-! # Corners and incidence in wall drawings -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Subdivision GroupOptimization.GeneralDeltaIP.Wall Tracks
open scoped Classical

theorem corners : Corners := by
  intro h high odd
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have ok : Point h (![2,2*h,2*h-1,1] i) (![1,1,h,h] i) := by
      fin_cases i <;> simp [Point, odd] <;> omega
    obtain ⟨v, x, y⟩ := (wallPoints h).2.1 _ _ ok
    refine ⟨v, ⟨x, y⟩, ?_⟩
    rintro w ⟨u, z⟩
    exact (wallPoints h).2.2 w v (u.trans x.symm) (z.trans y.symm)
  · intro i v hv
    fin_cases i <;> simp [corner, rimSite] at hv ⊢ <;> omega
  intro i j v hi hj
  fin_cases i <;> fin_cases j <;> simp [corner] at hi hj ⊢ <;> omega

private theorem incident {h : ℕ} (high : 2 ≤ h) (v : Site h) :
    ∃ i, lo h i = v ∨ hi h i = v := by
  have valid := (wallPoints h).1 v
  by_cases small : col v ≤ 2
  · have ok : Point h (col v + 1) (row v) := by
      unfold Point at valid ⊢
      split_ifs at valid ⊢ <;> omega
    obtain ⟨w, x, y⟩ := (wallPoints h).2.1 _ _ ok
    obtain ⟨i, l, _⟩ := (wallSteps h v w).mpr (.inl ⟨x.symm, y.symm⟩)
    exact ⟨i, .inl l⟩
  have ok : Point h (col v - 1) (row v) := by
    unfold Point at valid ⊢
    split_ifs at valid ⊢ <;> omega
  obtain ⟨w, x, y⟩ := (wallPoints h).2.1 _ _ ok
  obtain ⟨i, _, r⟩ := (wallSteps h w v).mpr (.inl ⟨by omega, y⟩)
  exact ⟨i, .inr r⟩

theorem endsInside : EndsInside := by
  intro M V a b X h W high
  have ends (e : Steps W.d) : W.nodes (source (lo h) W.d e) ∈ vertices a b X ∧
      W.nodes (target (hi h) W.d e) ∈ vertices a b X := by
    rcases W.reads e with ⟨l, r⟩ | ⟨r, l⟩
    · exact ⟨.inl ⟨_, W.sub e, l⟩, .inr ⟨_, W.sub e, r⟩⟩
    exact ⟨.inr ⟨_, W.sub e, l⟩, .inl ⟨_, W.sub e, r⟩⟩
  rintro _ ⟨v | ⟨e,j⟩, rfl⟩
  · obtain ⟨i, eq | eq⟩ := incident high v
    · simpa only [source, Fin.cases_zero, eq] using (ends ⟨i,0⟩).1
    · simpa only [target, Fin.lastCases_last, eq] using (ends ⟨i,Fin.last _⟩).2
  exact (ends ⟨e,j.succ⟩).1

end GroupOptimization.GeneralDeltaIP.WallGraph
