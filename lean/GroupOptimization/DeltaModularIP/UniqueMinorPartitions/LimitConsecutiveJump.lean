import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitConsecutiveJumpHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Lemma D.42, Step 4(a) (Consecutive roles). Each own tie of a site role
is adjacent to it in the limit jump graph. -/
theorem limitConsecutiveJump {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr)
    (x y : ReadingRole p) (_own : ReadingLimit.Own x y) :
    D.A.jump x y = 1 := by
  apply (limitConsecutiveJump_aux_hits D x y).mp
  exact ((Shared.Cross.read _ (limitConsecutiveJump_aux_order D _rec) x y).2
    ((limitConsecutiveJump_aux_spatial D _rec x y).mpr _own)).1

end GroupOptimization.DeltaModularIP
end
