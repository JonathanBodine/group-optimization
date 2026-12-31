import GeneralDeltaChallenges.Main
import TrimodularChallenges.Main

/-! # Solver interfaces for interchangeable promises -/

namespace GroupOptimization.GeneralDeltaIP

open GroupConstrainedIP GroupSFM.Machine

/-- One program on a promised class of integer instances. Membership in the
class may be a mathematical property for which no test is available. -/
def SolvesOn (P : Instance → Prop) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, P I →
    Solves q d e (I.m + I.n) I.input I.Correct

/-- The same convention with the rational input format of the trimodular paper. -/
def SolvesRationalOn (P : TrimodularIP.Instance → Prop) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : TrimodularIP.Instance, P I →
    Solves q d e (I.m + I.n) I.input I.Correct

end GroupOptimization.GeneralDeltaIP
