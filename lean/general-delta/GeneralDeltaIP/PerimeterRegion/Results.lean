import GeneralDeltaChallenges.PerimeterReady
import GeneralDeltaIP.TrackWall.Results

/-! # Distances to the perimeter and separation along a side -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Tracks

theorem thresholds : Thresholds := by
  intro h r size
  have room : stripWidth h + 12 ≤ spacing h := by
    unfold spacing guarding margin
    omega
  unfold stripWidth at room ⊢
  omega

theorem region : Region := by
  intro r h _ P
  constructor
  · rintro ⟨Q,hQ,near⟩
    change inside Q (2 * spacing h) at hQ
    unfold inside at hQ ⊢
    unfold far within close at near
    omega
  intro outside
  by_contra! none
  have left := none ⟨true,false⟩
  have right := none ⟨true,true⟩
  have bottom := none ⟨false,false⟩
  have top := none ⟨false,true⟩
  simp only [depth,insideOf,size,stripWidth,Bool.false_eq_true,↓reduceIte] at left right bottom top
  unfold inside at outside
  omega

theorem long : Long := by
  intro r h size e P Q hp hq sep
  have room := (thresholds h r size).2.2.2.1
  have p := (wallPoints r).1 P
  have q := (wallPoints r).1 Q
  unfold Point at p q
  unfold far within close at sep
  unfold depth insideOf Perimeter.size at hp hq
  unfold Gap along
  split_ifs at hp hq ⊢ <;> omega

end GroupOptimization.GeneralDeltaIP.Perimeter
