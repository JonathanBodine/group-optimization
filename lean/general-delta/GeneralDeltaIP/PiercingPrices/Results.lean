import GeneralDeltaChallenges.PiercingPrices
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas

/-! # Rational prices from a homogeneous fractional bound -/

namespace GroupOptimization.GeneralDeltaIP.Piercing

open Matrix Finset
open scoped Classical

/-- The budget multiplier in a Farkas certificate bounds every point load.
The homogeneous bound applies even when that multiplier vanishes. -/
theorem prices : Prices := by
  intro I P _ _ A b bound
  let M : Matrix (Unit ⊕ P ⊕ I) P ℚ :=
    Matrix.of (Sum.elim (fun _ _ ↦ 1) (Sum.elim
      (fun p q ↦ if p = q then -1 else 0) (fun i p ↦ -(if p ∈ A i then 1 else 0))))
  let d : Unit ⊕ P ⊕ I → ℚ :=
    Sum.elim (fun _ ↦ b) (Sum.elim (fun _ ↦ 0) (fun _ ↦ -1))
  suffices ∃ c, M *ᵥ c ≤ d by
    obtain ⟨c, hc⟩ := this
    refine ⟨c, fun p ↦ ?_, ?_, fun i ↦ ?_⟩
    · simpa [M, d, mulVec, dotProduct, ite_mul] using hc (.inr (.inl p))
    · simpa [M, d, mulVec, dotProduct] using hc (.inl ())
    · simpa [M, d, mulVec, dotProduct, ite_mul, mass] using hc (.inr (.inr i))
  by_contra hn
  obtain ⟨y, hy, eq, strict⟩ := (Matrix.not_exists_mulVec_le_iff M d).mp hn
  let t := y (.inl ())
  let w := fun i ↦ y (.inr (.inr i))
  have cap (p : P) : load A univ w p ≤ t := by
    have hp := congrFun eq p
    simp [vecMul, dotProduct, M, Fintype.sum_sum_type, mul_ite] at hp
    have nn : 0 ≤ y (.inr (.inl p)) := hy _
    unfold load w t
    linarith
  have scaled := bound w (fun i ↦ hy _) t (hy _) cap
  simp [d, dotProduct, Fintype.sum_sum_type] at strict
  unfold w t at scaled
  linarith

end GroupOptimization.GeneralDeltaIP.Piercing
