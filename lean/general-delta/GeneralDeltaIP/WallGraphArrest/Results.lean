import GeneralDeltaIP.WallGraphChannel.Results
import GeneralDeltaIP.WallGraphContacts.Results
import GeneralDeltaIP.WallGraphSpans.Results
import GeneralDeltaIP.WallGraphMatch.Results
import GeneralDeltaIP.WallGraphHalve.Results
import GeneralDeltaIP.WallGraphEscape.Results
import GeneralDeltaIP.WallGraphThin.Results
import GeneralDeltaIP.WallGraphReserve.Results
import GeneralDeltaIP.WallGraphBlock.Results

/-! # Restricting escape from one of many source blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem manySpans : ManySpans := manySpans_of_channel channel joinClique

theorem matchMarks : MatchMarks := matchMarks_of_halve halve

theorem escapeSpans : EscapeSpans := escapeSpans_of_match matchMarks

theorem arrest : Arrest := by
  intro M V I _ _ _ a b X h W B A T Y d p lack high blocks away apart low tied size
  have miss (i) := away.mono_left (blocks.1 i)
  have disj : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro v hi hj
    obtain ⟨x,rfl⟩ := blocks.1 i hi
    exact ne (blocks.2.2 i j x x hi hj (by unfold Tracks.far Tracks.within Tracks.close; omega))
  rcases blockMenger a b B A T disj miss apart with arms | cut
  · obtain ⟨x,S,spans⟩ := escapeSpans a b X h W B A T Y d (p*p) _ blocks miss away
      apart low tied size arms
    exact (lack.1 (manySpans a b X h W p x S (by simp) high spans)).elim
  exact cut

theorem saturate : Saturate := saturate_of_paths manySpans thinPath

end GroupOptimization.GeneralDeltaIP.WallGraph
