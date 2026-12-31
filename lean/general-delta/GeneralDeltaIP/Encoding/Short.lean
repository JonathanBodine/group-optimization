import GeneralDeltaIP.Encoding.Active
import GeneralDeltaIP.Encoding.Pack
import GeneralDeltaIP.Pricing.Composition

/-!
# Uniform reduction to one short labelled binary query

This implements the optimization reduction of 8eb034986983d9e2 and
9e0a563e0a7abc2f with the pivot variant. Both size bounds are Δ. The
reduction itself uses no algorithm for the comparison space or pricing.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

theorem shortReductionAt {Δ : ℕ} (hΔ : 1 ≤ Δ) (a : ℕ) : ShortReductionAt Δ a :=
  shortReduction_of_once fun {_ _ I} ↦ reductionPlan (I := I) hΔ

theorem shortReduction : ShortReduction :=
  fun _ hΔ a ↦ shortReductionAt hΔ a

/-- A solver on the diagonal parameter values suffices. -/
theorem promised {D a : ℕ} (hD : 1 ≤ D) (solve : BinarySolverAt D D a) :
    DistanceSolverAt D a :=
  (shortReductionAt hD a).compose solve

theorem distanceSolver (solve : BinarySolver) : DistanceSolver :=
  distanceSolver_of_binary shortReduction solve

theorem solvableAt {D : ℕ} (hD : 1 ≤ D) (structural : BoundedDistanceAt D)
    (solve : ∀ a, BinarySolverAt D D a) : SolvableAt D :=
  solvableAt_of_boundedDistance structural fun a ↦ promised hD (solve a)

theorem generalDelta_of_pricing (structural : BoundedDistance)
    (solve : BinarySolver) : GeneralDelta :=
  generalDelta_of_binary structural shortReduction solve

end GroupOptimization.GeneralDeltaIP.Pricing
