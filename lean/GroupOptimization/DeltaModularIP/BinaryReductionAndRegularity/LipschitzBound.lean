import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

/-- Lemma 5.5 (Lipschitz bound). The change in layer number is at most the symmetric
distance, hence at most twice the distance. This bounds layers by twice dreg and
gives the ceiling of m/2 as a lower bound for m copies of the Fano plane. -/
theorem lipschitzBound (V V' : BinarySpace E) :
    |(layers V : ℤ) - layers V'| ≤ dsym V V' ∧ dsym V V' ≤ 2 * dist V V' ∧
    layers V ≤ 2 * dreg V ∧
    ∀ {X : Type} [Fintype X] (W : BinarySpace X) (m : ℕ),
      FanoSum (· = fano) W m → (m + 1) / 2 ≤ dreg W := by
  refine ⟨?_, Binary.codimSum_le_twice_distance V V', Flag.lowerBound V, ?_⟩
  · rw [layers_eq, layers_eq, dsym_eq]
    have := Flag.lipschitz V V'
    have := Flag.lipschitz V' V
    have := Binary.codimSum_comm V V'
    rw [abs_le]
    omega
  · intro X _ W m h
    have bound := (fano_sum_nonregular h (by rintro _ rfl; exact fano_not_regular)).le_sigma
    have := bound.trans (Triangular.sigma_le_twice_regularDistance W)
    rw [dreg_eq]
    omega

end GroupOptimization.DeltaModularIP
end
