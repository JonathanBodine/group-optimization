import GeneralDeltaChallenges.RolesOrder
import GeneralDeltaIP.RolesLines.Results
import GeneralDeltaIP.RolesSmall.Results
import GeneralDeltaIP.CrossLinks.Results

/-! # Reachability and orientation for roles at a fixed displacement -/

namespace GroupOptimization.GeneralDeltaIP.Roles

open GroupOptimization.GeneralDeltaIP.Cross

theorem nearFacts : Near := by
  rintro X h k A P obs i j ⟨d, eq⟩
  have ord : ordered P := (sampled obs).2
  obtain ⟨inc, paths⟩ := lines obs
  have path := paths j
  have diag (u : Role A) : spatial P u u :=
    (inc u u).mpr (.inl (Filter.Eventually.of_forall fun _ ↦ rfl))
  have edge := (inc i (shift j d)).mpr (.inl eq)
  have link := (links P ord i _).1 edge
  have endLink := (links P ord j _).1 (diag j)
  have back := (lineWalk P ord _ _ path 0 d).2
  rw [shift_zero] at back
  have rows : tied P (.inl i) (.inl j) :=
    ⟨link.1.trans back.2, back.1.trans link.2⟩
  refine ⟨rows, ⟨rows.1.trans endLink.1, endLink.2.trans rows.2⟩, ?_, ?_⟩
  · obtain ⟨row, col⟩ := orientation P ord
    obtain ⟨b, orient⟩ := firstAlong P ord _ _ path
    have base := orient 0 0 (.inl rfl)
    rw [shift_zero] at base
    exact (row _ _ _ (diag i) edge).trans ((col _ _ _ edge (diag _)).trans
      ((orient d d (.inl rfl)).trans base.symm))
  · intro align
    have change := (smallChange obs i _ eq).1
    have jumps : (outer P).jump (shift j d) = (outer P).jump (shift j 0) := by
      rw [shift_zero, ← show (outer P).jump i = (outer P).jump j from align]
      funext c
      simp only [outer, Pi.add_apply, (change c).1, (change c).2.1]
    have inducedLine := (shifted obs).1 j
    have left := (inducedLine d d).mpr (.inl rfl)
    have right := (inducedLine 0 0).mpr (.inl rfl)
    rw [jumps, inducedLine] at left
    rw [← jumps, inducedLine] at right
    have zero : d = 0 := by omega
    rwa [zero, shift_zero] at eq

end GroupOptimization.GeneralDeltaIP.Roles
