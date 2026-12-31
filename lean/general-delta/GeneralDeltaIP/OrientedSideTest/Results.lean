import GeneralDeltaChallenges.OrientedTest
import GeneralDeltaIP.RolesSides.Results

/-! # A side comparison determined by the reading of a hit -/

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Roles GroupOptimization.GeneralDeltaIP.Cross

theorem sideTest : SideTest := by
  intro X h k A P obs i c b edge
  obtain ⟨_, live, rule⟩ := readings obs i c
  refine ⟨?_, fun dir ↦ rule edge b dir _⟩
  intro eq
  have diff : seen P i c b ≠ seen P i c (!b) := by
    cases b
    · exact edge
    · exact Ne.symm edge
  have off : ¬spatial P i c := fun sp ↦ diff (eq.symm.trans (live sp (!b)))
  have ord : ordered P := (sampled obs).2
  have tie := (nearFacts obs c c (equivalences.2.1.refl c)).2.1
  obtain ⟨_, _, pre, post, _⟩ := beforeLaws P ord
  have cmp : precedes P i c ∨ precedes P c i := by
    rcases (links P ord i c).2 off edge with h | h
    · exact .inl (post _ _ _ h.2 tie.2)
    · exact .inr (pre _ _ _ tie.1 h.2)
  have alt : toward P b i c ∨ toward P (!b) i c := by
    cases b
    · exact cmp
    · exact cmp.symm
  exact alt.resolve_right fun dir ↦ diff (eq.symm.trans (rule edge (!b) dir _))

end GroupOptimization.GeneralDeltaIP.Oriented
