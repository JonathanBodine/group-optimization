import GeneralDeltaChallenges.OrientedRun
import GeneralDeltaIP.OrientedView.Results
import GeneralDeltaIP.OrientedCoordinates.Results
import GeneralDeltaIP.RolesLines.Results

/-! # Moving positions on a common track -/

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Filter Sample Roles

theorem matchTracks : MatchTracks := by
  intro X h k A i b
  obtain ⟨a, fixed⟩ := stable A.G.one (fun x ↦ track (A.world x) (i.idx x))
  have distinct : ∀ᶠ z : X × X in view A.G b,
      A.world z.1 = A.world z.2 ∧ i.idx z.1 ≠ i.idx z.2 := by
    cases b
    · exact A.common.and i.move
    · exact (A.common.and i.move).mono fun _ e ↦ ⟨e.1.symm, Ne.symm e.2⟩
  filter_upwards [distinct, bothView A.G b fixed, bothView A.G b (i.room 0)]
    with z hz eq bounds
  obtain ⟨common, ne⟩ := hz
  rw [← common] at eq bounds
  refine ⟨common, eq.1.trans eq.2.symm, ?_⟩
  intro same
  have one := site_val (A.world z.1) _ bounds.1.1.le (by omega)
  have two := site_val (A.world z.1) _ bounds.2.1.le (by omega)
  rw [same] at one
  exact ne (one.symm.trans two)

theorem direction : Direction := by
  intro X h k A i b
  suffices run i b false ∨ run i b true from
    this.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
  unfold run
  rw [← Ultrafilter.eventually_or]
  filter_upwards [matchTracks i b] with z hz
  have law := interval (A.world z.1) false (i.idx z.1) (i.idx z.2)
  exact (law.2.2.1 hz.2.1 hz.2.2).imp_right
    (interval (A.world z.1) false (i.idx z.2) (i.idx z.1)).2.2.2.mp

end GroupOptimization.GeneralDeltaIP.Oriented
