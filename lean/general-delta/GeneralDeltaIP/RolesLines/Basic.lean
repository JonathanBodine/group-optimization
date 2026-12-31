import GeneralDeltaChallenges.RolesLines

/-! # Spatial jumps on the shifts of a moving role -/

namespace GroupOptimization.GeneralDeltaIP.Roles

open Filter Timed GroupOptimization.GeneralDeltaIP.Cross

theorem linesOf (extPath : Roles.Extend) : Lines := by
  intro X h k A P obs
  have observed (i j : Role A) : ∀ᶠ x in A.G.one,
      P.inner.jump i j = 1 ↔ i.idx x = j.idx x ∨ i.idx x = j.idx x + 1 := by
    filter_upwards [obs.diag i j false, obs.diag i j true, i.room 0, j.room 0]
      with x base total hi hj
    change (extend (A.world x)).base (i.idx x) (j.idx x) = P.inner.base i j at base
    change (extend (A.world x)).base (i.idx x) (j.idx x) +
      (extend (A.world x)).jump (i.idx x) (j.idx x) = P.inner.base i j + P.inner.jump i j at total
    rw [base] at total
    rw [← add_left_cancel total]
    exact (extPath _).2 _ _ hi.1.le (by omega) hj.1.le (by omega)
  constructor
  · intro i j
    unfold spatial same
    rw [← Ultrafilter.eventually_or]
    constructor
    · intro hit
      exact (observed i j).mono fun _ test ↦ test.mp hit
    · intro eq
      obtain ⟨x,test,atX⟩ := ((observed i j).and eq).exists
      exact test.mpr atX
  · intro i a b
    obtain ⟨x,test⟩ := (observed (shift i a) (shift i b)).exists
    simpa only [shift, add_assoc, add_right_inj] using test

end GroupOptimization.GeneralDeltaIP.Roles
