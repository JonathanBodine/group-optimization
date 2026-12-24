import TrimodularIP.TestsReduction
import TrimodularIP.SingleCall.Cramer
import TrimodularIP.SearchCode.Adaptive

/-!
# A strongly polynomial algorithm for trimodular integer programming

The three endpoints below have no external program hypotheses. The input,
execution model and cost bounds of the last one are specified in
`TrimodularChallenges.Main` and expanded in `challenge-trimodular.lean`.
-/

namespace GroupOptimization.TrimodularIP

namespace UnitBox

/-- Lemma 3.5. No trial rejects a qualifying integer point, and a trial
at least as large as the uniform weight bound or row count answers exactly. -/
theorem timedTests : TimedTests :=
  timedTests_of_paddedTests paddedTests

/-- Theorem 3.6. One binary-time solver for all admissible unit boxes. -/
theorem binarySolver : BinarySolver := binarySolver_of_paddedTests paddedTests

end UnitBox

/-- Theorem 1.1. The deterministic program is fixed before either
dimension or any coefficient of the instance is specified. The short
unit-box request is solved using the Cramer interval in Theorem 3.6. -/
theorem trimodular : Trimodular := SingleCall.composeCramer UnitBox.paddedTests chargedWeight

end GroupOptimization.TrimodularIP
