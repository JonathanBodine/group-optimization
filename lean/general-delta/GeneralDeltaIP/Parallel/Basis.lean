import GeneralDeltaChallenges.Parallel
import GeneralDeltaIP.Replication.Read
import GeneralDeltaIP.ThinTransport.Results

/-! # Transport of a parallel decomposition to another presentation

Equality of rational equation spaces identifies both real kernels and
the restricted equation spaces on either side of the partition.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Gain Cap

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {P Q : Family}

theorem parallel_of_fit (fit : Fits (Parallel P Q) T) :
    ∃ B : Finset (Fin N), Separable T B ∧ Fits P (restrictCols B T) ∧
      Fits Q (restrictCols (univ \ B) T) := by
  obtain ⟨_, U, eq, B, sep, left, right⟩ := fit
  have same (F : Finset (Fin N)) : rowSpace (restrictCols F U) = rowSpace (restrictCols F T) := by
    have read {k : ℕ} (R : Matrix (Fin k) (Fin N) ℤ) :
        rowSpace (restrictCols F R) = Replication.copies (rowSpace R) (F.orderEmbOfFin rfl) :=
      Replication.span_read _ _
    rw [read, read, eq]
  refine ⟨B, fun x hx ↦ real_kernel_mono eq.ge (sep x (real_kernel_mono eq.le hx)), ?_, ?_⟩
  · rw [Fits, ← same]
    exact left
  rw [Fits, ← same]
  exact right

end GroupOptimization.GeneralDeltaIP.Flow
