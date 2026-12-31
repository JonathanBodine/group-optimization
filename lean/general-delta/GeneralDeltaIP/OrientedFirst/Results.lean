import GeneralDeltaChallenges.OrientedSite
import GeneralDeltaIP.OrientedRun.Results
import GeneralDeltaIP.RolesSides.Results

/-! # The first reading at a moving site -/

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Roles GroupOptimization.GeneralDeltaIP.Cross

theorem firstOf (siteTest : AtSite) : Oriented.First := by
  intro X h k A P obs i b d prog
  have diag : spatial P i i := ((lines obs).1 i i).mpr (.inl (equivalences.1.refl i))
  have live := ((Cross.read P (sampled obs).2 i i).2 diag).1
  have start := (braced obs i i b d (detected obs i i b d prog live)).2
  have read := (readings obs i i).2.1 diag b
  filter_upwards [i.room 0, start, obs.diag i i (face P i b)] with x room init same
  have jump : (Roles.extend (A.world x)).jump (i.idx x) (i.idx x) = 1 :=
    ((extended (A.world x)).2 _ _ room.1.le (by omega) room.1.le (by omega)).mpr (.inl rfl)
  have low := (cutLaw (A.world x) d (i.idx x) (i.idx x) (face P i b)).1.mp
    (same.trans (read.trans init.symm))
  have high := (siteTest _ d _ _ jump).2.2
  by_contra ne
  have eq := (by decide : ∀ a c : Bool, a ≠ c → (!a) = c) _ _ ne
  rw [eq] at high
  exact low.not_ge high.le

end GroupOptimization.GeneralDeltaIP.Oriented
