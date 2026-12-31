import GeneralDeltaChallenges.Replay
import GeneralDeltaChallenges.RegularSolver
import GeneralDeltaChallenges.Window
import GeneralDeltaChallenges.Pivot
import GeneralDeltaChallenges.Weights

/-!
# Independent fixed-bound contracts

Each proposition has a single theorem of exactly that type in
`GeneralDeltaIP.Routes`. An implication states a reduction. The hypotheses
about the structural bound and the binary solver are separate goals.
-/

namespace GroupOptimization.GeneralDeltaIP

open IP GroupSFM.Machine

/-- Uniqueness refers to the execution and the encoded answer. -/
def Deterministic : Prop :=
  Function.Injective Instance.input ∧
  ∀ P : Instance → Prop, SolvesOn P →
    ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, P I →
      (∃! run : Cost × Value, IExec q I.input run.1 run.2) ∧
      ∀ t out, IExec q I.input t out →
        t.calls = 0 ∧ t.time ≤ (I.m + I.n + 2)^d ∧
        t.bits ≤ (I.m + I.n + I.input.width + 2)^e ∧
        ∃! a : Answer I.n, out = .ipAnswer a ∧ I.Correct a

def ReplayEquivalence : Prop := ∀ Δ, ReplayableAt Δ ↔ SolvableAt Δ

def SmallBounds : Prop := ∀ Δ, Δ ≤ 3 → SolvableAt Δ

def RegularSolvers : Prop := ∀ Δ, 1 ≤ Δ → ∀ k, RegularSolverAt Δ k

def StrictSolvers : Prop :=
  ∀ Δ, 1 ≤ Δ → SolvesOn fun I ↦ I.Promised Δ ∧ I.StrictlyModular

def DimensionSolvers : Prop :=
  ∀ Δ, 1 ≤ Δ → ∀ k : ℕ, SolvesOn fun I ↦ I.Promised Δ ∧ (I.n ≤ k ∨ I.m ≤ I.n + k)

def CapOne : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), Cap.AtMost L 1 → d₂ L = 0

def Preprocessing : Prop := ∀ Δ, 1 ≤ Δ → Window.Preprocessing Δ

def PivotConstruction : Prop := ∀ Δ, Pivot.Construction Δ

def WeightReduction : Prop :=
  ∀ D g a, Pricing.BinarySolverAt D g a → Pricing.ArbitraryWeightsAt D g a

def PricingReduction : Prop := Pricing.BinarySolver → DistanceSolver

def StructuralReduction : Prop := BoundedDistance → DistanceSolver → GeneralDelta

/-- One common comparison bound for all labels, for each fixed cap.
The two inputs can be proved independently. -/
def ViaPricing : Prop := BoundedDistance → Pricing.BinarySolver → GeneralDelta

/-- A weaker sufficient condition. For each remaining cap it suffices to
solve a single pricing promise that covers the kernels at that cap. -/
def RestrictedRoute : Prop :=
  (∀ D : ℕ, 4 ≤ D → ∃ a : ℕ, (∀ I : Instance, I.Promised D → d₂ I.kernel ≤ a) ∧
    Pricing.BinarySolverAt D D a) → GeneralDelta

end GroupOptimization.GeneralDeltaIP
