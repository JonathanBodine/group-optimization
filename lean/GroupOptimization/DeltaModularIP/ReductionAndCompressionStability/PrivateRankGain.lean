import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Equation (B.4), private rank gain in Lemma B.10. The sum of private
ranks on Z is |Z ∩ J|, one coordinate for each basis vector. The gain is
at least the rank lost on passing from K to the opposite shore. -/
theorem privateRankGain [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J R : Set E) (X : Set R) (Z : Set E) (h : Assignment V p J R X Z) :
    let K := proj (cleared V J) R
    finrank (ZMod 2) (sect V Z) = finrank (ZMod 2) V - r V Zᶜ ∧
    privateRank V p Z + r K Set.univ - r K Xᶜ ≤ finrank (ZMod 2) (sect V Z) := by
  intro K
  have hp : Block.Pivots V p J := h.bases
  have hZ : Block.Whole p Z := h.whole
  have full := rank_univ K
  rw [full, privateRank_eq hp hZ]
  have hr : finrank (ZMod 2) K = finrank (ZMod 2) (Block.center V J) :=
    (asSimplification h.simplify).rank
  have he : Block.Determines (Block.center V J) Xᶜ Zᶜ := h.right
  have h₁ := he.rank
  have h₂ := hp.rank_section hZ
  have h₃ := Binary.finrank_sectionSpace_add_finrank_project (Block.center V J) Z
  have h₄ := Binary.finrank_sectionSpace_add_finrank_project V Z
  change _ ∧ _ + _ - finrank (ZMod 2)
    (Binary.project (Binary.project (Block.center V J) R) Xᶜ) ≤ _
  rw [sect_eq, r, proj_eq]
  omega

end GroupOptimization.DeltaModularIP.Reduction
end
