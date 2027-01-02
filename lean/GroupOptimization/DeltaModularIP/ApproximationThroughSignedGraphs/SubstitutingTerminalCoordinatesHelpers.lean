import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.Definitions
import GroupOptimization.DeltaModularIP.Shared.PortMinor.PortExport

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

section SubstitutionProof

open Shared Shared.PortMinor Shared.PortSign Shared.Schur
  GroupConstrainedIP.MinorBounds

open Approx

variable {X : Type} [Fintype X] {s : ℕ}

theorem substitutingTerminalCoordinates_aux_cast {I Y : Type} {A : Matrix I Y ℤ}
    (h : TU A) : (overQ A).IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff]
  intro k f g
  obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff _).mp h k f g
  exact ⟨s, by rw [← SignType.intCast_cast, hs, Int.cast_det]; rfl⟩

variable {ι E₀ : Type} [Fintype ι] [Fintype E₀] {Y : ι → Type} [∀ i, Fintype (Y i)]
  (B : ∀ i, Block (Y i)) (C : Matrix (Fin s) (Approx.Channels B E₀) ℤ)

def substitutingTerminalCoordinates_aux_channel (i : ι) :=
  C.submatrix id (fun j ↦ .inl ⟨i, j⟩)

omit [∀ i, Fintype (Y i)] in
theorem substitutingTerminalCoordinates_aux_diag {Z : ι → Type}
    (M : ∀ i, Matrix (Fin (B i).r) (Z i) ℤ) (i : ι) :
    (C * fromBlocks (blockDiagonal' M) 0 0 (1 : Matrix E₀ E₀ ℤ)).submatrix id
      (fun j ↦ Sum.inl ⟨i, j⟩) = substitutingTerminalCoordinates_aux_channel B C i * M i := by
  ext a j
  simp only [submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_sum_type,
    fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp [substitutingTerminalCoordinates_aux_channel]
  · intro u _ hu
    exact Finset.sum_eq_zero fun k _ ↦ by rw [blockDiagonal'_apply_ne _ _ _ hu, mul_zero]
  · simp

end SubstitutionProof
end GroupOptimization.DeltaModularIP
end
