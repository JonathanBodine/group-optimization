import GeneralDeltaChallenges.TrackFringe
import GeneralDeltaIP.TrackGround.Results
import GeneralDeltaIP.TrackTrim.Results
import GeneralDeltaIP.TrackSpace.Results

/-! # Grounding the fringe of a subdivided wall -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Wall Subdivision

theorem wallGuard_of_arrangement (arr : SafeArrange) : WallGuard := by
  intro r h d D T size inner apart R J _ _ cards x g inj sub
  let t := h + d + 1
  change 2 * margin t ≤ r at size
  have mem (i : R) := sub (Set.mem_range_self i)
  have clear : Clear D x (margin t) :=
    ⟨fun i ↦ inner _ (mem i), fun i j near ↦ inj (apart _ (mem i) _ (mem j) near)⟩
  have budget : h + d + 1 = t := rfl
  obtain ⟨w, spaced, heights, placed⟩ :=
    arr r t d D x (by omega) (by omega) size clear
  obtain ⟨_, _, _, wide, _, _, _, slots⟩ := enough r t D x size clear
  have tall : 2*d + 2 ≤ count r t := by
    unfold margin at size
    unfold count
    omega
  let u := leftSlot ∘ owner D ∘ x
  have pos (i : R) : 2*t ≤ u i ∧ u i + 2*t + 1 ≤ width r :=
    ⟨(slots i).1, (slots i).2.1⟩
  have trimmed := trim (source (lo r) D) (target (hi r) D) (width r) (count r t) d
    (fringe D d) x u w (by omega) (by omega) (by
      intro i
      have := pos i
      have := heights i
      omega) placed
  refine groundLanes _ _ _ _ _ x g _ _ (by omega) (by omega) ?_ ?_ trimmed
  · intro i
    have := pos i
    have := heights i
    omega
  intro i j ne
  have gap := spaced i j ne
  simp only [Gap] at gap ⊢
  omega

end GroupOptimization.GeneralDeltaIP.Tracks
