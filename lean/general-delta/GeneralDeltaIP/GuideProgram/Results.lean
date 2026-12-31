import GeneralDeltaIP.GuideProgram.Families
import GeneralDeltaIP.GuideProgram.Active
import GeneralDeltaIP.GuideRoute.Results

/-! # A strongly polynomial IP solver with a supplied TU comparison -/

namespace GroupOptimization.GeneralDeltaIP

theorem guideTransfer : GuideTransfer := by
  intro Δ k a hΔ solve
  exact KernelGuide.finish fun {_ _ I _ T} ↦ KernelGuide.execute (I := I) (T := T) hΔ solve

theorem oneGainIP : OneGainIP :=
  fun Δ k hΔ ↦ guideTransfer Δ k 1 hΔ (Pricing.guidedOne Δ Δ k hΔ)

theorem guideRoute : GuideRoute := guideRoute_of_transfer guideTransfer

end GroupOptimization.GeneralDeltaIP
