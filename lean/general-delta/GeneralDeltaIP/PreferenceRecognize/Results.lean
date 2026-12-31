import GeneralDeltaChallenges.PreferenceChoice
import GeneralDeltaIP.OrientedTest.Results

/-! # Recognizing candidates from the columns on either side of a site -/

namespace GroupOptimization.GeneralDeltaIP.Preference

open Filter Roles Oriented GroupOptimization.GeneralDeltaIP.Cross

theorem recognize : Recognize := by
  intro X h k A P obs loc i j b d pass u
  have test := changeTest obs loc i j b d pass
  have align := (classify obs loc i u).1
  have move := (sideOrder obs b).2.2.2
  have refl := (equivalences (A := A)).2.1.refl
  unfold eligible candidate
  rw [Ultrafilter.eventually_or]
  constructor
  · rintro (eq | both)
    · obtain ⟨sameTrack,dir⟩ := gapOrder obs loc i j b d pass
      have nearU := equivalences.2.2.1 u j eq
      have rows : (outer P).jump u = (outer P).jump j := by
        funext c
        have h := (smallChange obs u j eq).1 c
        simp only [outer, Pi.add_apply, h.1, h.2.1]
      exact ⟨Eq.trans sameTrack rows.symm, (move i u i j (refl i) nearU).mpr dir, .inl eq⟩
    · have left := (test (shift u (-1))).mp (by
        simpa only [shift, sub_eq_add_neg] using both.mono (fun _ e ↦ e.2.2.1))
      have right := (test u).mp (both.mono fun _ e ↦ e.2.2.2)
      exact ⟨align.mpr ⟨left.1,right.1⟩,right.2.1,.inr right.2.2⟩
  · rintro ⟨sameTrack,dir,eq | before⟩
    · exact .inl eq
    right
    obtain ⟨left,right⟩ := align.mp sameTrack
    have nearU := equivalences.2.2.2 u (-1)
    have prev := (test (shift u (-1))).mpr
      ⟨left,(move _ _ _ _ (refl i) nearU).mp dir,(move _ _ _ _ nearU (refl j)).mp before⟩
    have here := (test u).mpr ⟨right,dir,before⟩
    filter_upwards [u.room 0,prev,here] with x room l r
    exact ⟨room.1,by simpa using room.2,by simpa only [sub_eq_add_neg,shift] using l,r⟩

end GroupOptimization.GeneralDeltaIP.Preference
