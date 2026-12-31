import GeneralDeltaChallenges.Pricing
import GeneralDeltaChallenges.Window
import GeneralDeltaChallenges.Bits

/-! # Mathematical reduction of a working box to labelled binary equations -/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open Matrix Polyhedra GroupSFM

/-- Every valid window has a binary model of bounded dimension with the
original structural promises. Its feasible points project onto exactly the
integer points in the window. A correct binary answer recovers a correct
answer for the original unbounded problem. This statement makes no claim
about the lengths of coefficients or the cost of constructing the model. -/
def WindowPricing : Prop :=
  ∀ {Δ a : ℕ} (I : Instance), I.Promised Δ → d₂ I.kernel ≤ a →
    ∀ Q : Window.Query I Δ, Q.Valid →
    ∃ (J : Center.Data) (decode : Vec ℤ J.n → Vec ℤ I.n),
      Eligible Δ Δ a J ∧
      J.size ≤ I.m - I.n + I.m * max 1 (2 * I.n * Δ) + Δ ∧
      (∀ x, (Q.lower ≤ I.A *ᵥ x ∧ I.A *ᵥ x ≤ Q.upper) ↔
        ∃ y, J.problem.Feasible y ∧ decode y = x) ∧
      ∀ z, J.problem.Correct z →
        match z with
        | .infeasible => I.Correct .infeasible
        | .optimal y => I.Correct (Q.recover (some (decode y)))
        | .unbounded _ _ => False

end GroupOptimization.GeneralDeltaIP.Pricing
