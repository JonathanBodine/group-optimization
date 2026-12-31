import GeneralDeltaIP.FiniteLP.Results
import GeneralDeltaIP.IndexLP.Results

/-! # Witnesses for linear programs on arbitrary finite index sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FiniteLP

open Finset Matrix
open scoped Classical

theorem optimalPair : OptimalPair := optimalPairOfProgram program

end GroupOptimization.GeneralDeltaIP.FiniteLP
