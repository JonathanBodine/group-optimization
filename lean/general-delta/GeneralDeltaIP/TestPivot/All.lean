import GeneralDeltaIP.TestPivot.Results
import GeneralDeltaIP.TestLists.Results
import GeneralDeltaIP.TestPartition.Results
import GeneralDeltaIP.TestRemove.Results

/-! # Generation after all choices of physical pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem removeUnpaired : RemoveUnpaired := remove_of_zero zeroUnpaired

theorem pairedTests : PairedTests := by
  intro E M I _ _ _ T L s r g C D Z P even mx grp all valid smaller paired
  obtain ⟨blocks,evenCount,no⟩ := partitions T L s r g C D Z P even mx grp all valid paired
  by_contra fail
  obtain ⟨four,y,step,one⟩ := listedTests T L s r g C D Z P even mx grp all
    valid smaller blocks evenCount fail
  exact no four y step one

theorem smaller_tests {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    {T : Rel E M} {s r : ℕ} (C : Space I) (even : EvenMarks T)
    (mx : Maximum T s r) (n : ℕ) : Smaller T s r C n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L g grp all D Z P valid lt
    by_contra fail
    have paired := removeUnpaired T L s r g C D Z P even mx grp all valid (ih _ lt) fail
    exact fail (pairedTests T L s r g C D Z P even mx grp all valid (ih _ lt) paired)

theorem allTests : AllTests := by
  intro E M I _ _ _ T L s r g C D Z P even mx grp all valid
  exact smaller_tests C even mx (D.ncard+1) L g grp all D Z P valid (Nat.lt_succ_self _)

end GroupOptimization.GeneralDeltaIP.Relations
