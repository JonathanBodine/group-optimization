import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Rational

/-! # The restricted route with bounded displayed coefficients -/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

theorem narrowRoute :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    (∀ D : ℕ, 4 ≤ D → ∃ a : ℕ, (∀ I : Shared.Instance,
      I.Promised D → d₂ I.kernel ≤ a) ∧ NarrowAt D D a) → SolvableForAllBounds := by
  intro h
  apply restrictedRoute
  intro D hD
  obtain ⟨a,bound,solve⟩ := h D hD
  exact ⟨a,bound,solve.strong.binary⟩

end GroupOptimization.DeltaModularIP.Shared.Pricing
