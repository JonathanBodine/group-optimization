import GeneralDeltaChallenges.AllGains
import GeneralDeltaIP.TableReduction.Assembly

/-! # Marked packing, small lifts and optimization with a rational comparison -/

namespace GroupOptimization.GeneralDeltaIP

namespace Gain

theorem centeredPacking : CenteredPacking := Packing.layoutReduction Packing.layoutPacking

theorem residueWidth : ResidueWidth := centeredReduction centeredPacking

theorem robustWidth : RobustWidth := widthReduction residueWidth

theorem interiorRecovery : InteriorRecovery := interiorViaWidth flatness robustWidth

theorem generalSplitting : GeneralSplitting := (liftInduction thinSupports interiorRecovery).1

theorem generalLift : GeneralLift := (liftInduction thinSupports interiorRecovery).2

theorem suppliedAll : SuppliedAll := fun D g k a hD ↦
  suppliedReduction D g k a hD (generalSplitting a _ (gainBound_pos k a hD))

end Gain

theorem Pricing.guidedAll : Pricing.GuidedAll := fun D g k a hD ↦
  Pricing.guidedTransfer D g k a (Gain.suppliedAll D g k a hD)

theorem guidedIP : GuidedIP := fun Δ k a hΔ ↦
  guideTransfer Δ k a hΔ (Pricing.guidedAll Δ Δ k a hΔ)

theorem finderReduction : FinderReduction := by
  intro find
  apply guideRoute
  intro Δ h
  obtain ⟨k,a,program⟩ := find Δ h
  exact ⟨k,a,program,Gain.generalSplitting a _ (Gain.gainBound_pos k a (by omega))⟩

end GroupOptimization.GeneralDeltaIP
