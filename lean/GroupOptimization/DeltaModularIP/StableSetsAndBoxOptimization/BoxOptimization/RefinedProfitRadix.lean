import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.RefinedProfitRadixHelpers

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

/-- Equation (18.1) (Refined profit). The sum of the coordinatewise endpoint minima
equals the given box minimum pMin, yielding the radix identity for every integral x.
Consequently, for x ∈ [ℓ,u] the low n digits of a(x) − 1 in base Q recover x − ℓ. -/
theorem refinedProfitRadix {n : ℕ} (p ℓ u x : Fin n → ℤ) (h : ℓ ≤ u) (pMin : ℤ)
    (hmin : IsLeast ((fun y ↦ p ⬝ᵥ y) '' Set.Icc ℓ u) pMin) :
    let Q := 2 + ∑ i, (u i - ℓ i)
    refinedProfit p ℓ u x = 1 + Q^n * (p ⬝ᵥ x - pMin) + ∑ i, Q^i.val * (x i - ℓ i) := by
  simp only [refinedProfit, (boxProfitMinimum p ℓ u h).unique hmin]

end GroupOptimization.DeltaModularIP.StableBox
end
