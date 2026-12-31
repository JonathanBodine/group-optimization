import GeneralDeltaIP.MatesSubsequence.Basic
import GeneralDeltaIP.MatesWords.Results

/-! # Matching-preserving subsequence selection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem pairWords : PairWords := pairWords_of_ordered orderedWords

end GroupOptimization.GeneralDeltaIP.Mates
