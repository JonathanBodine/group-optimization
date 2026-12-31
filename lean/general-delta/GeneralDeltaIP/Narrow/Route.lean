import GeneralDeltaIP.Narrow.Strong
import GeneralDeltaIP.Routes

/-! # The restricted route with bounded displayed coefficients -/

namespace GroupOptimization.GeneralDeltaIP.Pricing

theorem narrowRoute : NarrowRoute := by
  intro h
  apply restrictedRoute
  intro D hD
  obtain ⟨a,bound,solve⟩ := h D hD
  exact ⟨a,bound,solve.strong.binary⟩

end GroupOptimization.GeneralDeltaIP.Pricing
