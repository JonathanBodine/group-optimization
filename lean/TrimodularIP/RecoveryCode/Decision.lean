import TrimodularIP.RecoveryCode.Solver
import TrimodularIP.Compression.Timed
import TrimodularIP.Structural

/-! # Theorem 3.6 from the timed threshold procedure of Lemma 3.5 -/

namespace GroupOptimization.TrimodularIP.UnitBox

/-- The solver takes the original objective and no trial or width hint.
The literal-free machine is valid even with zero variables or no rows. -/
theorem binarySolver_of_paddedTests (tests : PaddedTests) : BinarySolver :=
  Recovery.solver timedCompression tests chargedWeight

end GroupOptimization.TrimodularIP.UnitBox
