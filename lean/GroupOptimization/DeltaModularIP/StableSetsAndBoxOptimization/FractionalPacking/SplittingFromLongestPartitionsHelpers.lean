import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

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

theorem splittingFromLongestPartitions_aux_graver
    {Y : Submodule ℤ (Fin n → ℤ)} {F : Matrix (Fin k) (Fin n) ℤ} {x : Fin n → ℤ}
    (hx : Graver (Y ⊓ kerZ F) x) : ZeroGraver Y F x := by
  refine ⟨hx.1.1, hx.1.2, hx.2.1, ?_⟩
  intro y hy he box
  by_cases hz : y = 0
  · exact .inl hz
  by_cases h : y = x
  · exact .inr h
  exfalso
  apply hx.2.2
  refine ⟨![y, x-y], splittingFromLongestPartitions_aux_parts.mpr ?_⟩
  have hm : y ∈ Y ⊓ kerZ F := ⟨hy, he⟩
  refine ⟨?_, ?_, ?_, by simp [Fin.sum_univ_two]⟩
  · intro i
    fin_cases i
    · exact hm
    · exact Submodule.sub_mem _ hx.1 hm
  · intro i
    fin_cases i
    · exact hz
    · exact sub_ne_zero.mpr (Ne.symm h)
  · intro i j
    have := box j
    fin_cases i <;> simp <;> omega

end GroupOptimization.DeltaModularIP.StableBox
end
