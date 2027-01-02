import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

/-- Corollary 5.10 (Fano exclusion). Fano packing is bounded by the two triangular
invariants. For a reduction of cap D the larger invariant is at most ⌊log₂ D⌋. -/
theorem fanoExclusion (V : BinarySpace E) :
    (pack V ≤ triCross V ∧ triCross V ≤ tri V) ∧
    ∀ {X : Type} [Fintype X] (L : RationalSpace X) (D : ℕ), μ L ≤ D →
      pack (bin L) ≤ tri (bin L) ∧ tri (bin L) ≤ Nat.log 2 D := by
  refine ⟨packing_inequalities V, ?_⟩
  intro X _ L D h
  obtain ⟨h₁, h₂⟩ := packing_inequalities (bin L)
  refine ⟨h₁.trans h₂, ?_⟩
  simp only [tri, list_iff]
  exact triangularBound D L (μ_le_iff.mp h)

end GroupOptimization.DeltaModularIP
end
