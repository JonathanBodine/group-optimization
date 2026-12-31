import GeneralDeltaChallenges.SceneryCuts
import GeneralDeltaIP.SceneryMask.Results
import GeneralDeltaIP.SceneryTest.Results
import GeneralDeltaIP.SceneryVisible.Results
import GeneralDeltaIP.SceneryWindow.Results
import GeneralDeltaIP.SceneryPin.Results
import GeneralDeltaIP.Replication.Read

/-! # Bounding an exposed graph test by the original flag count -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

theorem test : Test := testOf sample

theorem visible : Visible := visibleOf windowFix

theorem before : Before := by
  intro E V F I M N _ _ _ G S p A B P c D q u i win hc far near
  obtain ⟨sub,fixed,_⟩ := windowFix win hc
  obtain ⟨U,presents,bound⟩ := test (reroute G c) S D q u i far near
  rw [totalPin hc (fun _ h ↦ (sub h).1) fixed] at bound
  refine ⟨U,presents,bound.trans ?_⟩
  simpa only [Replication.copies_id] using Readout.copyFlags (total G) (A ∩ P) id

end GroupOptimization.GeneralDeltaIP.Scenery
