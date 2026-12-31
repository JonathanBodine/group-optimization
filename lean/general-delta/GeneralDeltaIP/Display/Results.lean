import GeneralDeltaIP.Display.Comparison
import GeneralDeltaIP.Display.Ratios

/-! # Normalization and finite ratios in rational displays -/

namespace GroupOptimization.GeneralDeltaIP.Display

theorem invariance : Invariance :=
  ⟨fun _ _ he hn ↦ ⟨spectrum_eq he hn,rho_eq he hn⟩,ratio_finite,
    fun _ _ ↦ magnitudes_subset_ratio,fun _ ↦ magnitudes_eq_one⟩

end GroupOptimization.GeneralDeltaIP.Display
