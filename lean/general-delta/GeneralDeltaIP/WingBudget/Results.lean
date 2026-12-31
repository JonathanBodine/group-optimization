import GeneralDeltaIP.WingBudget.Cost
import GeneralDeltaIP.PieceLimit.Results

/-! # One switching budget for a private word and the all-ones word

Partition a word and its complement separately. The combined family
partitions the all-ones word, so joint packing controls its mass deficit
and a single choice of signs bounds both export costs.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix

/-- The left summand partitions the requested word, while the full
family partitions the all-ones word. -/
theorem partition_of_pair {N h : ℕ} {M : Matrix (Fin h) (Fin N) ℤ}
    (tu : M.IsTotallyUnimodular) (one : M *ᵥ (1 : Fin N → ℤ) = 0)
    {x : Fin N → ℤ} (word : Word M x) :
    ∃ m n : ℕ, ∃ f : Fin m ⊕ Fin n → Fin N → ℤ,
      (∀ j, Piece M (f j)) ∧ ∑ j, f j = 1 ∧ ∑ j, f (.inl j) = x := by
  obtain ⟨m, a, ha, sa⟩ := piecePartition M tu x word
  obtain ⟨n, b, hb, sb⟩ := piecePartition M tu _ (word.complement one)
  refine ⟨m, n, Sum.elim a b, ?_, ?_, sa⟩
  · rintro (j | j)
    · exact ha j
    exact hb j
  simp [Fintype.sum_sum_type, sa, sb]

theorem budgetReduction : BudgetReduction := by
  intro switch s c
  obtain ⟨K, bound⟩ := switch s c
  refine ⟨2*c + 2*K, ?_⟩
  intro N h r I _ M P D pack one zero lim x word
  obtain ⟨m, n, f, pieces, all, left⟩ := partition_of_pair D.tu one word
  let w (j) := P *ᵥ f j
  have valid (j) : Allowed D.links (w j) := D.allowed (pieces j).2
  have total : ∑ j, w j = 0 := by
    unfold w
    rw [← mulVec_sum, all, zero]
  have limited : Limited w c := pieceLimit M P lim f pieces all
  have deficit := (pieceBound w c (fun j ↦ (valid j).1) total limited).1
  obtain ⟨η, signs, price⟩ := bound D.links pack w valid total limited
  refine ⟨η, signs, ?_⟩
  have full : D.cost 1 (fun _ ↦ η) ≤ (K : ℤ) :=
    (D.cost_le_exports η pieces all).trans price
  have partials (j : Fin m) := pieces (.inl j)
  rw [Fintype.sum_sum_type] at deficit price
  have localCost : D.cost x D.polarity ≤ 2 * (c : ℤ) :=
    (D.cost_le_deficit partials left).trans
      ((le_add_of_nonneg_right (sum_nonneg fun j _ ↦
        sub_nonneg.mpr (valid (.inr j)).1)).trans deficit)
  have exportCost : D.cost x (fun _ ↦ η) ≤ (K : ℤ) :=
    (D.cost_le_exports η partials left).trans
      ((le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)).trans price)
  omega

end GroupOptimization.GeneralDeltaIP.Flow
