import GeneralDeltaIP.GraphicTables.Marked

/-! # Graphic transfer tables by a bounded channel transversal -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Lanes

theorem graphicTables : GraphicTables := by
  intro q p hp
  obtain ⟨k, cut⟩ := deletion q p hp
  refine ⟨3*(k+1), fun L ↦ ⟨k*L, ?_⟩⟩
  intro G _ _ card cop I _ a v P D shape test H _ z τ w ker ok mark nn load
  obtain ⟨N, rep⟩ := present k z τ ok
  obtain ⟨X, small, hits⟩ := cut card cop N shape test
  let Y := X.image Prod.fst
  let c h i := if P.read (z h) i ∈ (P.entry i).high then (0 : ℝ) else w h
  calc
    _ ≤ ∑ h, ∑ i ∈ Y, c h i := by
      apply sum_le_sum
      intro h _
      obtain ⟨i,hi,lo⟩ := charged shape small hits (ker h) (rep h) (mark h)
      have nonneg (j) (_ : j ∈ Y) : 0 ≤ c h j := by unfold c; split <;> simp [nn]
      simpa [c, lo] using single_le_sum nonneg hi
    _ ≤ ∑ _i ∈ Y, (L : ℝ) := by rw [sum_comm]; exact sum_le_sum fun i _ ↦ load i
    _ = ((Y.card * L : ℕ) : ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr (Nat.mul_le_mul_right L (card_image_le.trans small))

end GroupOptimization.GeneralDeltaIP.Packing
