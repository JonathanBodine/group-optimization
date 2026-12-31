import GeneralDeltaChallenges.RolesMoving
import GeneralDeltaIP.RolesLines.Results
import GeneralDeltaIP.CrossWalk.Results

/-! # Moving coordinates and invariance under translation -/

namespace GroupOptimization.GeneralDeltaIP.Roles

open Filter Sample GroupOptimization.GeneralDeltaIP.Cross

theorem equivalences : Equivalences := by
  intro X h k A
  have eqv : Equivalence (same (A := A)) := by
    refine ⟨fun _ ↦ Eventually.of_forall fun _ ↦ rfl, ?_, ?_⟩
    · exact fun h ↦ h.mono fun _ e ↦ e.symm
    · exact fun h g ↦ (h.and g).mono fun _ e ↦ e.1.trans e.2
  have incl (i j : Role A) (hij : same i j) : near i j :=
    ⟨0, by rwa [shift_zero]⟩
  refine ⟨eqv, ⟨fun i ↦ incl i i (eqv.refl i), ?_, ?_⟩, incl, ?_⟩
  · rintro i j ⟨d, hd⟩
    refine ⟨-d, hd.mono ?_⟩
    intro x hx
    simp only [shift] at hx ⊢
    omega
  · rintro i j l ⟨d, hd⟩ ⟨e, he⟩
    refine ⟨e+d, (hd.and he).mono ?_⟩
    intro x hx
    simp only [shift] at hx ⊢
    omega
  · exact fun i d ↦ ⟨-d, by rw [shift_add, add_neg_cancel, shift_zero]; exact eqv.refl i⟩

theorem moving : Moving := by
  intro X h k A f move bound
  have fixed : Sample.fixed A.G (fun x ↦ ((A.world x).n : ℤ)) :=
    A.common.mono fun _ eq ↦ congrArg (fun F : Frame h k ↦ (F.n : ℤ)) eq
  exact ⟨⟨f, move, interior A.G f _ move fixed bound⟩, rfl⟩

theorem translateOf (nr : Near) : Translate := by
  intro X h k A P obs i j u v hi hj
  obtain ⟨iu, _, fi, _⟩ := nr obs i u hi
  obtain ⟨jv, _, fj, _⟩ := nr obs j v hj
  obtain ⟨_, _, pre, post, _⟩ := beforeLaws P (sampled obs).2
  refine ⟨⟨?_, ?_⟩, fi, fj⟩
  · exact fun ij ↦ pre _ _ _ iu.2 (post _ _ _ ij jv.1)
  · exact fun uv ↦ pre _ _ _ iu.1 (post _ _ _ uv jv.2)

end GroupOptimization.GeneralDeltaIP.Roles
