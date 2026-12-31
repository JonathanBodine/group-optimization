import GeneralDeltaChallenges.PreferenceLeast
import GeneralDeltaIP.PreferenceRecognize.Results
import GeneralDeltaIP.PreferenceLift.Results

/-! # Excluding failures of the strict order on candidates -/

namespace GroupOptimization.GeneralDeltaIP.Preference

open Filter Roles

theorem firstChoiceOf (fail : Failure) (cmp : Preference.Compare) : FirstChoice := by
  intro X h k A P obs loc i j b d pass
  by_contra notFirst
  have bad := Ultrafilter.eventually_not.mpr notFirst
  choose! a c e witness using fun x ↦ fail (A.world x) d (i.idx x) (j.idx x)
  have wrong := bad.mono witness
  obtain ⟨u,rfl⟩ := lift i j b d pass a (wrong.mono fun _ h ↦ h.1)
  obtain ⟨v,rfl⟩ := lift i j b d pass c (wrong.mono fun _ h ↦ h.2.1)
  obtain ⟨w,rfl⟩ := lift i j b d pass e (wrong.mono fun _ h ↦ h.2.2.1)
  have test := recognize obs loc i j b d pass
  have au := ((test u).mp (wrong.mono fun _ h ↦ h.1)).1
  have av := ((test v).mp (wrong.mono fun _ h ↦ h.2.1)).1
  have aw := ((test w).mp (wrong.mono fun _ h ↦ h.2.2.1)).1
  obtain ⟨_,irrefl,trans,_⟩ := sideOrder obs b
  obtain ⟨x,⟨_,_,_,uv,vw,issue⟩,uu',uv',vw',uw'⟩ :=
    (wrong.and ((cmp obs i u u b d pass.1 au au).and
      ((cmp obs i u v b d pass.1 au av).and
        ((cmp obs i v w b d pass.1 av aw).and (cmp obs i u w b d pass.1 au aw))))).exists
  rcases issue with eq | miss
  · rw [← eq] at uv
    exact irrefl u (uu'.mp uv)
  exact miss (uw'.mpr (trans u v w (uv'.mp uv) (vw'.mp vw)))

end GroupOptimization.GeneralDeltaIP.Preference
