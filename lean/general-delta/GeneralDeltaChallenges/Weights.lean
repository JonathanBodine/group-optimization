import GeneralDeltaChallenges.Pricing

/-! # Binary pricing with arbitrary integral weights

For the replicated query in 8eb034986983d9e2(3) we may postpone objective
compression until after replication. The running time below can depend on
the width of the equations and box, independently of the objective width.
The bound on intermediate registers still charges the full input.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupConstrainedIP GroupSFM.Machine

/-- Input of the binary problem with the objective arrays omitted. -/
def nonobjective (J : Center.Data) : Value :=
  .pair J.L.input (.pair (.integerMatrix J.sys.T) (.pair (.integerVector J.sys.b)
    (.pair (.ends J.sys.lower) (.ends J.sys.upper))))

/-- The input to the machine is still the entire original instance. -/
def ArbitraryWeightsAt (D g a : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ J : Center.Data, Eligible D g a J →
    Solves q d e (J.size + (nonobjective J).width) J.input J.problem.Correct

end GroupOptimization.GeneralDeltaIP.Pricing
