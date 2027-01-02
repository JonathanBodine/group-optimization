import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.SplittingAndRounding
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.SplittingFromLongestPartitionsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open private largeWidthForcesMarkedPacking_aux_max
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open Shared.splittingFromLongestPartitions_aux_Proof
open private splittingFromLongestPartitions_aux_primitive splittingFromLongestPartitions_aux_parts
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

/-- Corollary 17.12 (Graver length). Every conformal decomposition in kerℤ T
of a Graver element of the stacked integer kernel has uniformly bounded length. -/
theorem graverLength (k D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    ∃ B' : ℕ, ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ),
      Admissible D T F → ∀ z, Graver (kerZ (T.fromRows F)) z →
        ∀ {r : ℕ} (y : Fin r → Fin n → ℤ), Partition (kerZ T) z y → r ≤ B' := by
  obtain ⟨B, _, _, hB, _, _, split, _⟩ := splittingAndRounding k D hk hD
  refine ⟨(2 * B * B.factorial)^k, ?_⟩
  intro n m T F h z hz r y hy
  have eq : kerZ (T.fromRows F) = kerZ T ⊓ kerZ F := by
    ext v
    change (T.fromRows F) *ᵥ v = 0 ↔ T *ᵥ v = 0 ∧ F *ᵥ v = 0
    constructor
    · intro hv
      exact ⟨funext fun i ↦ congrFun hv (.inl i), funext fun i ↦ congrFun hv (.inr i)⟩
    · rintro ⟨ht, hf⟩
      funext i
      cases i with
      | inl i => exact congrFun ht i
      | inr i => exact congrFun hf i
  rw [eq] at hz
  exact splittingFromLongestPartitions_aux_graverLength
    (splittingFromLongestPartitions_aux_bound.mp (split T F h).1).2 hB z
    (splittingFromLongestPartitions_aux_graver hz) y (splittingFromLongestPartitions_aux_parts.mp hy)

end GroupOptimization.DeltaModularIP.StableBox
end
