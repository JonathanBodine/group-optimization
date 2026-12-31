import GeneralDeltaChallenges.Pricing

/-!
# Pricing with small displayed coefficients

The cap is insensitive to invertible row operations. Coefficient size is
a separate restriction on the actual input. Neither a change of basis nor
a comparison space is supplied to the solver.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP

structure ShortInput (D k : ℕ) (J : Center.Data) : Prop where
  entry : ∀ i j, |J.sys.T i j| ≤ ((D.factorial * D : ℕ) : ℤ)
  demand : ∀ i, |J.sys.b i| ≤ ((J.n * (D.factorial * D) : ℕ) : ℤ)
  price : (Value.fractions J.c).width ≤ (J.n + 2)^k

/-- Each fixed cost-width degree allows its own solver. -/
def NarrowAt (D g a : ℕ) : Prop :=
  ∀ k : ℕ, ∃ (q : ICode) (d e : ℕ), ∀ J : Center.Data,
    Eligible D g a J → ShortInput D k J →
      Solves q d e (J.size + J.input.width) J.input J.problem.Correct

/-- All displayed entries, demands and prices are unrestricted in size.
The width bound for intermediate registers still includes the actual input. -/
def StrongAt (D g a : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ J : Center.Data, Eligible D g a J →
    Solves q d e J.size J.input J.problem.Correct

def PricingEquivalence : Prop :=
  ∀ D g a, (BinarySolverAt D g a ↔ NarrowAt D g a) ∧ (NarrowAt D g a ↔ StrongAt D g a)

def NarrowRoute : Prop :=
  (∀ D : ℕ, 4 ≤ D → ∃ a : ℕ, (∀ I : GeneralDeltaIP.Instance,
    I.Promised D → d₂ I.kernel ≤ a) ∧ NarrowAt D D a) → GeneralDelta

end GroupOptimization.GeneralDeltaIP.Pricing
