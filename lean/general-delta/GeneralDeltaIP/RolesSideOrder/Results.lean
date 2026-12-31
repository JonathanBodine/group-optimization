import GeneralDeltaChallenges.RolesSides
import GeneralDeltaIP.RolesOrder.Results

/-! # Strict orders and consecutive aligned roles -/

namespace GroupOptimization.GeneralDeltaIP.Roles

open GroupOptimization.GeneralDeltaIP.Cross

theorem sideOrder : SideOrder := by
  intro X h k A P obs b
  obtain ⟨irr, _, _, _, chain⟩ := beforeLaws P (sampled obs).2
  refine ⟨fun i j ↦ by cases b <;> rfl, ?_, ?_, ?_⟩
  · intro i
    cases b <;> exact irr (.inl i)
  · intro i j k ij jk
    cases b
    · exact chain _ _ _ ij jk
    · exact chain _ _ _ jk ij
  · intro i j u v iu jv
    cases b
    · exact (translate obs i j u v iu jv).1
    · exact (translate obs j i v u jv iu).1

theorem directions : Directions := by
  intro X h k A P obs i j eq
  have self : same j j := Filter.Eventually.of_forall fun _ ↦ rfl
  have diag : spatial P j j := ((lines obs).1 j j).mpr (.inl self)
  have nearSelf : near j j := ⟨0, by rwa [shift_zero]⟩
  by_cases sp : spatial P i j
  · have nearIJ : near i j := by
      rcases ((lines obs).1 i j).mp sp with e | e
      · exact ⟨0, by rwa [shift_zero]⟩
      · exact ⟨1, e⟩
    exact .inl ((nearFacts obs i j nearIJ).2.2.2 eq)
  have ord : ordered P := (sampled obs).2
  have seen : hits P i j := by
    rw [(hit obs i j).1, show (outer P).jump i = (outer P).jump j from eq]
    exact (hit obs j j).1.mp ((hit obs j j).2 nearSelf |>.mpr diag)
  have tie := (nearFacts obs j j nearSelf).2.1
  obtain ⟨_, _, pre, post, _⟩ := beforeLaws P ord
  right
  rcases (links P ord i j).2 sp seen with e | e
  · exact .inl (post _ _ _ e.2 tie.2)
  · exact .inr (pre _ _ _ tie.1 e.2)

theorem nearest : Nearest := by
  rintro X h k A P obs b i j ⟨ij, dir, gap⟩
  have flip := (sideOrder obs b).1
  unfold aligned at ij
  constructor
  · refine ⟨ij.symm, (flip i j).mp dir, ?_⟩
    intro u ju rev back
    exact gap u (ij.trans ju) ((flip i u).mpr back) ((flip u j).mpr rev)
  · rintro u ⟨iu, next, noMid⟩
    have choice : same j u ∨ toward P b j u ∨ toward P b u j := by
      have cmp := directions obs j u (ij.symm.trans iu)
      cases b
      · exact cmp
      · exact cmp.imp_right Or.symm
    rcases choice with same | after | prior
    · exact same
    · exact (noMid j ij dir after).elim
    · exact (gap u iu next prior).elim

end GroupOptimization.GeneralDeltaIP.Roles
