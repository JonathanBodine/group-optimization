import GeneralDeltaChallenges.SignLiftExtract
import GeneralDeltaIP.SignLift.Results
import GeneralDeltaIP.CliqueLift.Projection
import GeneralDeltaIP.RationalWallLoss.Results

/-! # Reading a binary wall on a rational space of cap one -/

namespace GroupOptimization.GeneralDeltaIP.SignLift

open Binary Cap Subdivision Wall
open scoped Classical

theorem read : Read := by
  intro E I _ _ L f _
  exact ⟨Clique.Lifting.read_le L f,
    (distance_comm _ _).trans_le (RationalWall.projectionLoss_le L f)⟩

/-- At cap one the reduction loses no rank on the selected steps, so
the graphic lift gives a signing on exactly the original subdivision. -/
theorem onOne : OnOne := by
  rintro E _ L r cap ⟨D,f,inj,wall⟩
  obtain ⟨small,dist⟩ := read L f inj
  have zero := dist.trans (Nat.log_mono_right (b := 2) cap)
  rw [Nat.log_one_right] at zero
  have eq := (distance_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero zero)
  obtain ⟨s,hs⟩ := graphic (source (lo r) D) (target (hi r) D) _
    (small.trans cap) (eq.trans wall)
  exact ⟨D,s,f,inj,hs⟩

end GroupOptimization.GeneralDeltaIP.SignLift
