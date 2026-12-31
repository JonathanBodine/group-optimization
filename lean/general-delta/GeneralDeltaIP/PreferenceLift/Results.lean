import GeneralDeltaChallenges.PreferenceChoice
import GeneralDeltaIP.OrientedGap.Results
import GeneralDeltaIP.RolesSides.Results

/-! # A candidate in a moving gap is a moving coordinate -/

namespace GroupOptimization.GeneralDeltaIP.Preference

open Filter Sample Roles Oriented

private theorem inGap {h k : ℕ} {F : Frame h k} {i j c : ℤ} {d : Bool}
    (g : gap F d i j) (ch : Changes F d i j c) :
    pos F d i (!entry F d i) < cut F d (track F i) c ∧
    cut F d (track F i) c < pos F d j (entry F d j) :=
  (switched F d i j c _ _ g.2.1.2.1 (g.2.1.2.2 _ _)).mp ch

theorem lift : Preference.Lift := by
  intro X h k A i j b d pass f cand
  apply moving A f
  · unfold candidate at cand
    rcases Ultrafilter.eventually_or.mp cand with same | changes
    · filter_upwards [both A.G same, j.move] with z eq ne
      rwa [eq.1, eq.2]
    have diff : ∀ᶠ z : X × X in view A.G b, f z.1 ≠ f z.2 := by
      filter_upwards [matchTracks i b, pass.2.1, bothView A.G b pass.2.2,
        bothView A.G b changes] with z common sep gaps ch
      intro eq
      have low := (inGap gaps.1 ch.1.2.2.2).2
      have high := (inGap gaps.2 ch.2.2.2.2).1
      rw [← common.1, ← common.2.1, ← eq] at high
      exact (lt_trans low (sep _ _)).not_ge high.le
    cases b
    · exact diff
    · have rev : ∀ᶠ z : X × X in A.G.pair, f z.2 ≠ f z.1 := diff
      exact rev.mono fun _ ne ↦ ne.symm
  · filter_upwards [cand, pass.2.2] with x c g
    rcases c with eq | ch
    · rw [eq]
      exact g.2.1.1
    · exact ⟨ch.1.le, ch.2.1.le⟩

end GroupOptimization.GeneralDeltaIP.Preference
