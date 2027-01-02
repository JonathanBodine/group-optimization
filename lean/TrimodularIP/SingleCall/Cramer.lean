import TrimodularIP.SingleCall.Allowance
import TrimodularIP.RecoveryCode.CramerSolver

/-! # Theorem 1.1 from the original bisection interval of Theorem 3.6 -/

namespace GroupOptimization.TrimodularIP.SingleCall

open GroupConstrainedIP Certificates GroupSFM.Machine

/-- The only objective compression in this composition is the one
in Proposition 2.3. Use that reduction's shortness guarantee for
the bisection loop, which operates on the objective as received. -/
theorem composeCramer (tests : UnitBox.PaddedTests) (mass : WeightOfChargedCircuits) :
    Trimodular := by
  have input : Act initial source := Act.arg _ rfl
  obtain ⟨z,hz,ok⟩ := reduction.byMeasured limit_time input
    (byAllowance (UnitBox.Recovery.cramerSolver tests mass))
  obtain ⟨q,d,e,run⟩ := Act.finish (N := size) (src := source) (h := source_words)
    (accept := answer) hz ok
  exact ⟨q,d,e,fun I h ↦ run ⟨I,h⟩⟩

end GroupOptimization.TrimodularIP.SingleCall
