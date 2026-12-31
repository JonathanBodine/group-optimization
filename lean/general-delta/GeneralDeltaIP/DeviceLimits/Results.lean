import GeneralDeltaChallenges.DeviceLimits
import GeneralDeltaIP.DeviceSteps.Forward
import GeneralDeltaIP.DeviceWidth.Results

/-! # Rank after one compression and width after two -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Module Relations
open GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

theorem firstRank : FirstRank := by
  rintro h g mono E M _ _ U _ cuts ⟨C,_,t,s,Y,W,Z,f,fr,pol,dist,hu,rfl⟩ S
  have control := sizeEdit U W Z g h mono cuts pol dist
  have ranks : OnCuts (fun V b ↦ finrank (ZMod 2) V ≤ b) (Z.map f) (budget g h) := by
    apply move_cuts fr hu (moved_mono mono h) (fun D a ↦ Nat.card D ≤ a)
      (fun V b ↦ finrank (ZMod 2) V ≤ b) (fun D ↦ min_le_iff.mp (control D))
    intro A B a b d ab small cost
    have rank := (project Z (t ⁻¹' B)).finrank_le
    rw [finrank_pi,← Nat.card_eq_fintype_card] at rank
    have low := (clipSize t s Y f fr Z hu A B).trans (rank.trans (small.trans ab))
    exact (finrank_le_finrank_add_distance _ _).trans (Nat.add_le_add low cost)
  exact min_le_iff.mpr (ranks S)

theorem secondWidth : SecondWidth := by
  intro h g mono E M I _ _ _ U V W cuts step₁ step₂ S
  have ranks : OnCuts (@Tight) V (budget g h) := by
    intro A
    exact (min_le_iff.mp (firstRank h g mono U V cuts step₁ A)).imp Or.inl Or.inl
  have near := (second (nonregularity V) h _ (budget_mono mono h) V W le_rfl ranks step₂).2 S
  exact min_le_iff.mpr (near.imp (productWidth _ _) (productWidth _ _))

end GroupOptimization.GeneralDeltaIP.Device
