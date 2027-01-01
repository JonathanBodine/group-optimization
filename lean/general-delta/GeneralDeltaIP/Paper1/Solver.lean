import GeneralDeltaIP.Paper1.Core
import GeneralDeltaIP.Solution.Results
import GeneralDeltaIP.Comparison.Results

/-! # Theorem 1.5, first assertion -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

/-- At each fixed cap and group order the binary subroutine is called only
after strongly polynomial normalization of its coefficients and objective.
No structural comparison, upper bound on a register or LP oracle is input. -/
theorem boxSolver : BoxSolver := by
  intro D g hD hg
  obtain ⟨a,near⟩ := boundedDistance D hD
  exact Box.solveAt (Pricing.binarySolver D g hD hg a).narrow near

end GroupOptimization.GeneralDeltaIP.Paper.S1
