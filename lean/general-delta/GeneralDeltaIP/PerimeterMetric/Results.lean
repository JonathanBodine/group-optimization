import GeneralDeltaChallenges.PerimeterMetric
import GeneralDeltaIP.TrackWall.Results

/-! # Colors of neighboring wall sites and depth of the central region -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Tracks

/-- A neighborhood projects to at most one full period in each coordinate. -/
private theorem same_coordinate {x y z k : ℕ} (hy : close k x y) (hz : close k x z)
    (eq : y % (2*k+1) = z % (2*k+1)) : y = z := by
  unfold close at hy hz
  rcases lt_trichotomy y z with lt | same | gt
  · have dvd := (Nat.modEq_iff_dvd' lt.le).mp eq
    have := Nat.le_of_dvd (by omega) dvd
    omega
  · exact same
  have dvd := (Nat.modEq_iff_dvd' gt.le).mp eq.symm
  have := Nat.le_of_dvd (by omega) dvd
  omega

theorem colors : Colors := by
  intro r k
  constructor
  · intro P
    unfold far within close
    omega
  · exact fun h ↦ ⟨h.1.symm,h.2.symm⟩
  intro P Q R hq hr eq
  exact (wallPoints r).2.2 Q R
    (same_coordinate hq.1 hr.1 (congrArg Fin.val (congrArg Prod.fst eq)))
    (same_coordinate hq.2 hr.2 (congrArg Fin.val (congrArg Prod.snd eq)))

theorem central : Central := by
  intro r h size P hp
  change within (r / 1000) (col P) (row P) r (r/2) at hp
  change inside P (2*spacing h)
  unfold within close at hp
  unfold inside
  omega

end GroupOptimization.GeneralDeltaIP.Perimeter
