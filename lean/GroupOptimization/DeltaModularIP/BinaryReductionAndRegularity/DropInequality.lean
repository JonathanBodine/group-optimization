import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.ReductionAndDuality

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

/-- Lemma 5.4 (Drop inequality). The nonnegative projection rank drop and the two
spreads fit inside the original spread. Connectivity drops by at most twice the spread.
Both differences are signed. -/
theorem dropInequality (L : RationalSpace E) (S : Set E) :
    0 ≤ rankDrop L S ∧
    (spread (proj L S) : ℤ) + spread (sect L Sᶜ) + rankDrop L S ≤ spread L ∧
    0 ≤ (conn L S : ℤ) - conn (bin L) S ∧ (conn L S : ℤ) - conn (bin L) S ≤ 2 * spread L := by
  obtain ⟨h, hS⟩ := drop_at_cut L S
  refine ⟨h, hS, ?_⟩
  obtain ⟨hc, hT⟩ := drop_at_cut L Sᶜ
  have rank {K : Type} [Field K] (U : Submodule K (E → K)) :
      conn U S + finrank K U = finrank K (proj U S) + finrank K (proj U Sᶜ) := by
    rw [conn_eq]
    exact Binary.cutOrder_add_finrank U S
  have := rank L
  have := rank (bin L)
  have dim := (reductionAndDuality L).2.1
  unfold rankDrop at h hS hc hT
  omega

end GroupOptimization.DeltaModularIP
end
