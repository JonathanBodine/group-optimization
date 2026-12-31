import GeneralDeltaChallenges.PreferenceChoice
import GeneralDeltaIP.OrientedTest.Results

/-! # Orienting the candidates and reading their relative order -/

namespace GroupOptimization.GeneralDeltaIP.Preference

open Filter Sample Roles Oriented
open GroupOptimization.GeneralDeltaIP.Cross

private theorem contact {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}
    (obs : observes A P) {i u : Role A} (aligned' : aligned P i u) : hits P i u := by
  have diag : spatial P u u := ((lines obs).1 u u).mpr (.inl (equivalences.1.refl u))
  have live := ((Cross.read P (sampled obs).2 u u).2 diag).1
  rw [(hit obs i u).1, show (outer P).jump i = (outer P).jump u from aligned']
  exact (hit obs u u).1.mp live

private theorem turnFollows {h k : ℕ} (F : Frame h k) (d : Bool) (i u : ℤ) :
    follows F (track F i) (track F u) d (turn F d i u) := by
  by_cases h : follows F (track F i) (track F u) d false
  · simp [turn,h]
  obtain ⟨e,ok⟩ := compatible F (track F i) (track F u) d
  cases e
  · exact (h ok).elim
  · simpa [turn,h] using ok

theorem turnOfTrack : Turn := by
  intro X h k A P obs i u b d motion eq
  obtain ⟨e,prog⟩ := direction u b
  obtain ⟨f,fixed⟩ := stable A.G.one (fun x ↦ turn (A.world x) d (i.idx x) (u.idx x))
  have follow : ∀ᶠ x in A.G.one,
      follows (A.world x) (track (A.world x) (i.idx x)) (track (A.world x) (u.idx x)) d f := by
    filter_upwards [fixed] with x hx
    rw [← hx]
    exact turnFollows _ _ _ _
  have law := transfer i u u b d e f (detected obs _ _ _ _ motion (contact obs eq))
    (detected obs _ _ _ _ prog (contact obs rfl)) follow
  exact ⟨e,prog,fixed.mono fun _ hx ↦ hx.trans law⟩

theorem compare : Preference.Compare := by
  intro X h k A P obs i u v b d motion iu iv
  obtain ⟨e,prog,fixed⟩ := turnOfTrack obs i u b d motion iu
  have uv : aligned P u v := by
    unfold aligned at iu iv ⊢
    exact iu.symm.trans iv
  have live := contact obs uv
  have init := (braced obs u v b e (detected obs u v b e prog live)).2
  have opposite : (!face P u b) = face P u (!b) := by cases b <;> simp [face]
  filter_upwards [fixed,firstFace obs u b e prog,init,obs.diag u v (face P u (!b))]
    with x eq first start read
  unfold earlier
  rw [eq,first,opposite,start]
  unfold Oriented.val
  rw [read]
  exact sideTest obs u v b live

end GroupOptimization.GeneralDeltaIP.Preference
