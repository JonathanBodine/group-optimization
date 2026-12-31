import GeneralDeltaChallenges.Routes
import GeneralDeltaIP.Contract.Determinism
import GeneralDeltaIP.Contract.Replay
import GeneralDeltaIP.Reuse.RegularCases
import GeneralDeltaIP.Reuse.Trimodular
import GeneralDeltaIP.Regularity.Closure
import GeneralDeltaIP.Encoding.Short

/-! # Assembly of the publicly stated reductions and special cases -/

namespace GroupOptimization.GeneralDeltaIP

theorem deterministic : Deterministic :=
  ⟨Instance.input_injective, fun _ h ↦ h.deterministic⟩

theorem replayEquivalence : ReplayEquivalence := fun _ ↦ replayableAt_iff

theorem smallBounds : SmallBounds := fun _ h ↦ solvableAt_of_le_three h

theorem regularSolvers : RegularSolvers := fun _ h k ↦ regularSolverAt h k

theorem strictSolvers : StrictSolvers := fun _ h ↦ solvesOn_strictlyModular h

theorem dimensionSolvers : DimensionSolvers := fun _ h k ↦ solvesOn_boundedDimensions h k

theorem capOne : CapOne := fun _ h ↦ d₂_eq_zero_of_cap_one h

theorem preprocessing : Preprocessing := fun _ h ↦ Window.preprocessing h

theorem pivotConstruction : PivotConstruction := Pivot.construction

theorem weightReduction : WeightReduction := fun _ _ _ h ↦ h.arbitraryWeights

theorem pricingReduction : PricingReduction := Pricing.distanceSolver

theorem structuralReduction : StructuralReduction := generalDelta_of_boundedDistance

theorem viaPricing : ViaPricing := Pricing.generalDelta_of_pricing

theorem restrictedRoute : RestrictedRoute := by
  intro h
  apply generalDelta_iff_from_four.mpr
  intro D hD
  obtain ⟨a, bound, solve⟩ := h D hD
  exact (Pricing.promised (by omega) solve).solve bound

end GroupOptimization.GeneralDeltaIP
