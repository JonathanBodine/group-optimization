import GeneralDeltaIP.GuideRoute.Compose
import GeneralDeltaIP.Guided.Results
import GeneralDeltaIP.Routes

/-! # Sufficient conditions for the original integer program

For each cap above three, the comparison finder and the splitting
bound need only refer to the same fixed distance and gain parameters.
The single-gain route uses the guided solver directly.
-/

namespace GroupOptimization.GeneralDeltaIP

theorem guideRoute_of_transfer (transfer : GuideTransfer) : GuideRoute := by
  intro h Δ hΔ
  by_cases small : Δ ≤ 3
  · exact smallBounds Δ small
  obtain ⟨k,a,find,split⟩ := h Δ (by omega)
  have supplied := Gain.suppliedReduction Δ Δ k a hΔ split
  exact find.solve (transfer Δ k a hΔ (Pricing.guidedTransfer Δ Δ k a supplied))

theorem guideOneRoute_of_one (one : OneGainIP)
    (h : ∀ Δ : ℕ, 4 ≤ Δ → ∃ k, GuideFinder Δ k 1) : GeneralDelta := by
  intro Δ hΔ
  by_cases small : Δ ≤ 3
  · exact smallBounds Δ small
  obtain ⟨k,find⟩ := h Δ (by omega)
  exact find.solve (one Δ k hΔ)

end GroupOptimization.GeneralDeltaIP
