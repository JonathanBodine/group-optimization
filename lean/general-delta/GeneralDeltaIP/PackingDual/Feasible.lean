import GeneralDeltaIP.PackingDual.Scale
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas

/-! # Rational covering prices from a fractional packing bound -/

namespace GroupOptimization.GeneralDeltaIP.Gain.PackingDual

open Matrix Finset

/-- The three blocks of rows impose the budget, nonnegativity of prices,
and a unit price for each word. A Farkas certificate would pack these
words with weight exceeding the scaled budget. -/
theorem feasible {N b : ℕ} {P : (Fin N → ℤ) → Prop} (bound : Packed P b)
    {ι : Type} [Fintype ι] (f : ι → Fin N → ℤ) (hf : ∀ j, P (f j)) :
    ∃ c : Fin N → ℚ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) ≤ (b : ℚ) ∧
      ∀ j, 1 ≤ ∑ i, c i * (f j i : ℚ) := by
  let A : Matrix (Unit ⊕ Fin N ⊕ ι) (Fin N) ℚ :=
    Matrix.of (Sum.elim (fun _ _ ↦ 1) (Sum.elim
      (fun i k ↦ if i = k then -1 else 0) (fun j k ↦ -(f j k : ℚ))))
  let d : Unit ⊕ Fin N ⊕ ι → ℚ :=
    Sum.elim (fun _ ↦ b) (Sum.elim (fun _ ↦ 0) (fun _ ↦ -1))
  suffices ∃ c, A *ᵥ c ≤ d by
    obtain ⟨c, hc⟩ := this
    refine ⟨c, fun i ↦ ?_, ?_, fun j ↦ ?_⟩
    · simpa [A, d, mulVec, dotProduct, ite_mul] using hc (.inr (.inl i))
    · simpa [A, d, mulVec, dotProduct] using hc (.inl ())
    · simpa [A, d, mulVec, dotProduct, mul_comm] using hc (.inr (.inr j))
  by_contra hn
  obtain ⟨y, hy, eq, strict⟩ := (Matrix.not_exists_mulVec_le_iff A d).mp hn
  let t := y (.inl ())
  let w := fun j ↦ y (.inr (.inr j))
  have load (i : Fin N) : ∑ j, w j * (f j i : ℚ) ≤ t := by
    have hi := congrFun eq i
    simp [vecMul, dotProduct, A, Fintype.sum_sum_type, mul_ite] at hi
    have nn : 0 ≤ y (.inr (.inl i)) := hy _
    unfold w t
    linarith
  have scaled : ∑ j, w j ≤ (b : ℚ) * t := by
    have hs := scale bound f hf (fun j ↦ (w j : ℝ))
      (fun _ ↦ Rat.cast_nonneg.mpr (hy _)) (t : ℝ) (Rat.cast_nonneg.mpr (hy _))
      (fun i ↦ by exact_mod_cast load i)
    exact_mod_cast hs
  simp [d, dotProduct, Fintype.sum_sum_type] at strict
  unfold w t at scaled
  linarith

end GroupOptimization.GeneralDeltaIP.Gain.PackingDual
