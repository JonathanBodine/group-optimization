import GroupOptimization.DeltaModularIP.Defs

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- B.7, estimate (3). Rank and corank both bound the distance to regularity,
all cut orders and the branch-width. -/
theorem rankCorankBounds [Fintype E] (X : BinarySpace E) :
    let b := min (finrank (ZMod 2) X) (Nat.card E - finrank (ZMod 2) X)
    dreg X ≤ b ∧ (∀ A, conn X A ≤ b) ∧ branchWidth X ≤ b := by
  intro b
  have width := Binary.branchWidth_le_rank (Binary.dual X)
  rw [Binary.branchWidth_dual, Binary.finrank_dual] at width
  unfold b
  rw [Nat.card_eq_fintype_card, dreg_eq, branchWidth_eq]
  refine ⟨le_min (Binary.regularDistance_le_finrank X) (Binary.regularDistance_le_corank X),
    fun A ↦ ?_, le_min (Binary.branchWidth_le_rank X) width⟩
  rw [conn_eq, ← Binary.finrank_dual]
  exact le_min (Binary.cutOrder_le_finrank X A) (Binary.cutOrder_le_finrank_dual X A)

end GroupOptimization.DeltaModularIP.Reduction
end
