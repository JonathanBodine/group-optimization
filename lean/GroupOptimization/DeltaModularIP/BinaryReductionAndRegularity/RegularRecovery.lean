import Challenges.DeltaModularIP.Shared.Matroids
import Challenges.DeltaModularIP.Shared.ReadoutBounds
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors
import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularAdvance

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

/-- Theorem 6.12 (Regular recovery). For each a, given only a binary basis and the
promise of distance at most a, find a full-row-rank TU matrix within K₁ of the input
space after reduction. The basis has at most n rows and constant bit width, so the
run takes polynomial bit time in n + 1. -/
theorem regularRecovery (a : ℕ) :
    ∃ (K₁ : ℕ) (q : Program) (d e : ℕ), ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      LinearIndependent (ZMod 2) A.row →
      (∃ V', Regular V' ∧ dist (binarySpan A) V' ≤ a) →
      StrongRun q d e (r + n) (binaryInput A) (RegularOutput (binarySpan A) K₁) := by
  obtain ⟨q, d, e, run⟩ := RecoverRegular.explicit_ok a
  refine ⟨RecoverRegular.budget (2 * a), .code q, d, e, ?_⟩
  intro r n A _ h
  apply strongRun_code.mpr
  obtain ⟨t, out, ht, hc, time, bits, p, T, hT, hd, hout⟩ :=
    run A (Binary.regularDistance_le_iff.mpr h)
  obtain ⟨tu, independent⟩ := (realizes_iff T).mp hT
  exact ⟨t, out, ht, hc, time, bits, p, T, tu, independent, hd, hout⟩

end GroupOptimization.DeltaModularIP
end
