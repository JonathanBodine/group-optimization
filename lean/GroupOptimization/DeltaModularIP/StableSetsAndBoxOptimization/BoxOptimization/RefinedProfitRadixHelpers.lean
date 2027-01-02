import Challenges.DeltaModularIP.Shared.Blocks
import GroupOptimization.DeltaModularIP.Shared.ProgramBounds
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open ProgramBounds (Fast Solves)

/-- Minimize a linear profit over the entire box, choosing one endpoint per coordinate. -/
theorem boxProfitMinimum {n : ℕ} (p ℓ u : Fin n → ℤ) (h : ℓ ≤ u) :
    IsLeast ((fun y ↦ p ⬝ᵥ y) '' Set.Icc ℓ u) (∑ i, min (p i * ℓ i) (p i * u i)) := by
  let y := fun i ↦ if p i < 0 then u i else ℓ i
  have hy : y ∈ Set.Icc ℓ u := by
    constructor <;> intro i <;> dsimp [y] <;> split <;> first | exact h i | exact le_rfl
  constructor
  · refine ⟨y,hy,Finset.sum_congr rfl ?_⟩
    intro i _
    change p i * (if p i < 0 then u i else ℓ i) = min (p i * ℓ i) (p i * u i)
    by_cases neg : p i < 0
    · rw [if_pos neg, min_eq_right (mul_le_mul_of_nonpos_left (h i) neg.le)]
    · rw [if_neg neg, min_eq_left (mul_le_mul_of_nonneg_left (h i) (le_of_not_gt neg))]
  rintro _ ⟨x,hx,rfl⟩
  apply Finset.sum_le_sum
  intro i _
  rcases le_total 0 (p i) with hi | hi
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_left (hx.1 i) hi)
  · exact min_le_of_right_le (mul_le_mul_of_nonpos_left (hx.2 i) hi)

end GroupOptimization.DeltaModularIP.StableBox
end
