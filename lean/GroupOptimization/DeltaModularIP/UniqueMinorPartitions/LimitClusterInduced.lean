import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitConsecutiveJumpHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Lemma D.42, Step 4(c) (Induced paths). Within each cluster the edges are
exactly the consecutive site and tie pairs of its two-way infinite path. -/
theorem limitClusterInduced {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr)
    (P : Fin p) (i j : ℤ) :
    D.A.jump (P, i) (P, j) = 1 ↔ i = j ∨ i = j + 1 := by
  have line := Shared.Cross.induced _ (limitConsecutiveJump_aux_order D _rec)
    _ _ (limitConsecutiveJump_aux_line D _rec P)
  rw [limitConsecutiveJump_aux_outer] at line
  exact line i j

end GroupOptimization.DeltaModularIP
end
