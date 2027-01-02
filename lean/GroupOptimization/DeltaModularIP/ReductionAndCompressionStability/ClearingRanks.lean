import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Clearing (C3). On a union of blocks clearing removes exactly the private
rank and preserves connectivity. The zero columns on J may be kept on either shore. -/
theorem clearingRanks [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J Z : Set E) (bases : PrivateBases V p J) (whole : Whole p Z) :
    r V Z = privateRank V p Z + r (cleared V J) Z ∧ conn V Z = conn (cleared V J) Z := by
  rw [privateRank_eq bases whole, conn_eq, conn_eq]
  obtain ⟨dim, eq⟩ := Block.clear_eq V p J Z bases whole
  exact ⟨dim.symm.trans (add_comm _ _), eq.symm⟩

end GroupOptimization.DeltaModularIP.Reduction
end
