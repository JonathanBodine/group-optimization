import GeneralDeltaChallenges.TerminalStrong
import GeneralDeltaChallenges.RegularFromCap

/-! # Lemma 4.3 and Theorem 4.5, short bases and explicit TU recovery

A tagged integer matrix has one finite vector per row. The two output
size bounds give a quadratic word count and a fixed register width at
each cap D. The input may contain arbitrarily large integers.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S4

open GroupSFM GroupSFM.Machine GroupConstrainedIP RecoverRegular

def ShortBasis : Prop :=
  ∀ D : ℕ, 0 < D → ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ),
    LinearIndependent ℚ (overQ H).row → Cap.rho (Cap.rowSpace H) ≤ D →
    Runs q d e (r+n) (capSource H) fun y ↦
      ∃ M : Matrix (Fin r) (Fin n) ℤ, y = .integerMatrix M ∧
        LinearIndependent ℚ (overQ M).row ∧ Cap.rowSpace M = Cap.rowSpace H ∧
        (∀ i j, |M i j| ≤ (D.factorial * D : ℕ)) ∧
        y.words ≤ 2*n*n + 2*n + 1 ∧ y.width ≤ (D.factorial * D).size + 2

/-- The two input formats in Theorem 4.5. The two programs use the
same output bound, namely the recursive budget H at 2a. The integral
input may be an arbitrary generating matrix. -/
def RegularRecovery : Prop := RecoverRegular.Explicit ∧ RecoverRegular.Ridge

end GroupOptimization.GeneralDeltaIP.Paper.S4
