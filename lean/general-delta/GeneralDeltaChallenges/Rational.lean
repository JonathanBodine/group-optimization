import GeneralDeltaChallenges.Programs

/-! # Rational costs and rank-order minors at a fixed determinant bound -/

namespace GroupOptimization.GeneralDeltaIP

open IP

/-- The trimodular input and answer conventions at arbitrary Δ. There is no
column independence promise. The objective consists of integer numerators
and positive denominators, which need not be in lowest terms. -/
def RationalAt (Δ : ℕ) : Prop :=
  SolvesRationalOn fun I ↦ RankMinors I.A Δ

/-- Both directions preserve the determinant bound. The two programs may
have different polynomial degrees. -/
def RationalEquivalence : Prop :=
  ∀ Δ : ℕ, 1 ≤ Δ → (SolvableAt Δ ↔ RationalAt Δ)

end GroupOptimization.GeneralDeltaIP
