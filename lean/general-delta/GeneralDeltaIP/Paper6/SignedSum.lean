import GeneralDeltaIP.Paper6.SignedMinor
import GeneralDeltaIP.Paper6.Localization

/-! # Theorem 6.1(2) for coordinate components supplied separately -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Matrix

theorem signedSumOracle : SignedSumOracle := by
  intro s g hg
  obtain ⟨q,d,e,run⟩ := SumBox.solveSum
    (S1.boxSolver (2^s) g (Nat.one_le_pow _ _ (by decide)) hg)
  refine ⟨q,d,e,fun J m h ↦ run J ⟨m,fun i ↦ ?_⟩⟩
  obtain ⟨hi,p,B,⟨W⟩,eq⟩ := h i
  refine ⟨hi,?_,m⟩
  change Cap.AtMost (Cap.rowSpace (J.P i).Aᵀ) (2^s)
  rcases eq with row | ker
  · rw [row]; exact (signedCap B W).1
  rw [ker]; exact (signedCap B W).2

end GroupOptimization.GeneralDeltaIP.Paper.S6
