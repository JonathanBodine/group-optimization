import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.RankLossProduct
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SplittingSymmetricDistance

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

/-- Lemma 10.4 (Splitting the defect). The defects of the projection on X
and the section on its complement sum to at most the defect of the pair. -/
theorem splittingDefect {E : Type} [Fintype E] (L : RationalSpace E) (V : BinarySpace E)
    (X : Set E) :
    defect (proj L X) (proj V X) + defect (sect L Xᶜ) (sect V Xᶜ) ≤ defect L V := by
  let j := finrank ℚ (proj L X) - finrank (ZMod 2) (proj (bin L) X)
  have pay : j + Nat.log 2 (μ (proj L X)) + Nat.log 2 (μ (sect L Xᶜ)) ≤ Nat.log 2 (μ L) := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_log_le_self 2 (Shared.Cap.rho_pos (proj L X)).ne'))
        (Nat.pow_log_le_self 2 (Shared.Cap.rho_pos (sect L Xᶜ)).ne')).trans
          (rankLossProduct L X)
  have hp : dsym (bin (proj L X)) (proj (bin L) X) = j := by
    rw [dsym_eq, bin_eq, proj_eq, proj_eq, bin_eq, Shared.Binary.codimSum_comm,
      Shared.Binary.codimSum_of_le (Shared.Saturation.project_modTwo_le L X),
      Shared.Saturation.finrank_modTwo]
    rfl
  have hs : dsym (bin (sect L Xᶜ)) (sect (bin L) Xᶜ) = j := by
    rw [dsym_eq, bin_eq, sect_eq, sect_eq, bin_eq, Shared.Binary.codimSum_of_le
      (Shared.Saturation.modTwo_sectionSpace_le L Xᶜ),
      Shared.Saturation.finrank_modTwo,
      Shared.Saturation.sectionSpace_gain_eq_project_loss, compl_compl]
    rfl
  have triangle {F : Type} [Fintype F] (A B C : BinarySpace F) :
      dsym A C ≤ dsym A B + dsym B C := Shared.Binary.codimSum_triangle A B C
  have hproj := triangle (bin (proj L X)) (proj (bin L) X) (proj V X)
  have hsect := triangle (bin (sect L Xᶜ)) (sect (bin L) Xᶜ) (sect V Xᶜ)
  have hcut := splittingSymmetricDistance (bin L) V X
  unfold defect
  omega

end GroupOptimization.DeltaModularIP
end
