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

/-- Equation (18.2) (Affine price bound). When the intercept is zero or tight
at an exact point, the pair is a certificate precisely when the intercept is
nonnegative and the affine price bounds a at every level congruent to t. -/
theorem affinePriceBound {n k₀ : ℕ} (F : Matrix (Fin k₀) (Fin n) ℤ) (t : Fin k₀ → ℤ)
    (p ℓ u : Fin n → ℤ) (h : ℓ ≤ u) (X : Set (Fin n → ℤ)) (hX : X ⊆ Set.Icc ℓ u)
    (j : ℕ) (hj : 1 ≤ j) (z : ℚ) («λ» : Fin k₀ → ℚ)
    (htight : z = 0 ∨ ∃ x ∈ exactSlice X F t, z = refinedProfit p ℓ u x) :
    ExactPriceCertificate X F t (refinedProfit p ℓ u) j z «λ» ↔
      0 ≤ z ∧ ∀ x ∈ X, (∀ i, (j : ℤ) ∣ (F *ᵥ x - t) i) →
        (refinedProfit p ℓ u x : ℚ) ≤ z + «λ» ⬝ᵥ intVec ℚ (F *ᵥ x - t) := by
  have mem (x : Fin n → ℤ) : F *ᵥ x ∈ residue t j ↔ ∀ i, (j : ℤ) ∣ (F *ᵥ x - t) i := by
    constructor
    · rintro ⟨w, hw⟩ i
      exact ⟨w i, by rw [hw, add_sub_cancel_left, Pi.smul_apply, nsmul_eq_mul]⟩
    · intro hd
      choose w hw using hd
      exact ⟨w, sub_eq_iff_eq_add'.mp (funext fun i ↦ by
        rw [hw, Pi.smul_apply, nsmul_eq_mul])⟩
  exact ⟨fun h ↦ ⟨h.1, fun x hx hd ↦ h.2.1 x ⟨hx, (mem x).2 hd⟩⟩,
    fun h ↦ ⟨h.1, fun x hx ↦ h.2 x hx.1 ((mem x).1 hx.2), htight⟩⟩

end GroupOptimization.DeltaModularIP.StableBox
end
