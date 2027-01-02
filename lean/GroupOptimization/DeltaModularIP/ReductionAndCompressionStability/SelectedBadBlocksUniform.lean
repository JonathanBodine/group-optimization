import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.SelectedBadBlocks
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.SixElementParcels

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

section

/-- Lemma B.13 (Selected bad blocks). Suppose κ(V) ≤ k and the blocks have order at most
two and private bases. Every internally four-connected minor of the center has distance
at most a to regularity, and the center represents every direction of each order-two block.
Select bad order-two blocks so that every cut respecting the partition has order at least
twice the smaller number selected on either side. A uniform B.12 threshold n₀ for k + 8a + 1
parcels suffices for all such choices. For every ℓ ≥ max(6,n₀), the number selected is
strictly less than 2(8a+1)(ℓ+8a). -/
theorem selectedBadBlocksUniform (k a : ℕ) :
    ∃ n₀ : ℕ, ParcelThreshold (k + 8 * a + 1) n₀ ∧
      ∀ ℓ : ℕ, max 6 n₀ ≤ ℓ →
        ∀ {E C : Type} [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
          (J : Set E) (M : Finset C), layers V ≤ k → InternalBound (sect V Jᶜ) a →
          Selection V p J M → M.card < 2 * (8 * a + 1) * (ℓ + 8 * a) := by
  obtain ⟨n₀,h⟩ := sixElementParcels (k + 8 * a + 1) (by omega)
  refine ⟨n₀,h,?_⟩
  intro ℓ large E C _ _ V p J M hk center sel
  exact selectedBadBlocks k a n₀ ℓ h large V p J M hk center sel

end
end GroupOptimization.DeltaModularIP.Reduction
end
