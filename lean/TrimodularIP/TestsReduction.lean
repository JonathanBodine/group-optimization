import TrimodularIP.UnitReduction
import TrimodularIP.RecoveryCode.Decision

/-! # The main theorem from the timed threshold procedure of Lemma 3.5 -/

namespace GroupOptimization.TrimodularIP

/-- The only program supplied here performs the threshold test on
all padded trials. This reduction includes doubling, optimization and all changes
of coordinates back to the arbitrary-rank input. -/
theorem trimodular_of_tests (tests : UnitBox.PaddedTests) : Trimodular :=
  trimodular_of_unitBox (UnitBox.binarySolver_of_paddedTests tests)

end GroupOptimization.TrimodularIP
