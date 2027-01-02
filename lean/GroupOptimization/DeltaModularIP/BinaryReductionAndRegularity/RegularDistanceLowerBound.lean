import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.LipschitzBound
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.SharpLayerBound

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

/-- Corollary 5.8 (Lower bound). The logarithmic lower bound is realized under each
positive cap D, and hence applies to every constant in Theorem A. -/
theorem regularDistanceLowerBound (D : ℕ) (hD : 1 ≤ D) :
    (∃ (X : Type) (_ : Fintype X) (L : RationalSpace X),
      μ L ≤ D ∧ Nat.log 2 D ≤ dreg (bin L)) ∧
    ∀ C, RegularBound D C → Nat.log 2 D ≤ C := by
  obtain ⟨W, cap, _, count⟩ :=
    (sharpLayerBound (⊥ : RationalSpace Empty)).2 (Nat.log 2 D)
  have upper : μ W ≤ D := cap.trans_le (Nat.pow_log_le_self _ (by omega))
  have lower : Nat.log 2 D ≤ dreg (bin W) := by
    have := (lipschitzBound (bin W) (bin W)).2.2.1
    omega
  refine ⟨⟨_, inferInstance, W, upper, lower⟩, fun C h ↦ lower.trans (h.1 _
    ⟨_, inferInstance, W, upper, Or.inl ?_⟩)⟩
  let f : Fin (14 * Nat.log 2 D) ↪ ↥((∅ : Set (Fin (14 * Nat.log 2 D)))ᶜ) :=
    ⟨fun i ↦ ⟨i, by simp⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
  refine ⟨∅, f, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hy.1
  · intro hx
    exact ⟨_, ⟨x, ⟨hx, LinearMap.mem_ker.mpr (by
      funext i
      exact (i.property (by simp)).elim)⟩, rfl⟩, rfl⟩

end GroupOptimization.DeltaModularIP
end
