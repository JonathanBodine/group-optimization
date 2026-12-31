import GeneralDeltaChallenges.Potential
import GeneralDeltaIP.Regularity.Closure
import GeneralDeltaIP.Cap.Duality

/-! # Recognizing regularity from generators of the kernel

It suffices to give a TU matrix whose rows lie in the kernel and
whose rational perpendicular annihilates the whole real kernel.
Rational double perpendicularity identifies its row space, and
complementary minors transfer the cap back to the equations.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.PotentialRegular

open Matrix Cap
open Binary (dual mem_dual dual_dual)

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

def embed (x : Fin N → ℚ) : Fin N → ℝ := fun i ↦ x i

theorem dot_zero {x y : Fin N → ℚ} : embed x ⬝ᵥ embed y = 0 ↔ x ⬝ᵥ y = 0 := by
  rw [← Rat.cast_eq_zero (α := ℝ)]
  simp only [dotProduct, embed, Rat.cast_sum, Rat.cast_mul]

theorem mem_kernel {x : Fin N → ℚ} :
    x ∈ dual (rowSpace T) ↔ realMatrix T *ᵥ embed x = 0 := by
  rw [dual_rowSpace, LinearMap.mem_ker, mulVecLin_apply, funext_iff,
    funext_iff (f := realMatrix T *ᵥ embed x)]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.zero_apply, Pi.zero_apply, ← Rat.cast_eq_zero (α := ℝ)]
  simp only [realMatrix, embed, mulVec, dotProduct, map_apply, Int.coe_castRingHom,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

theorem embed_row {J : Type} (A : Matrix J (Fin N) ℤ) (i : J) :
    embed ((overQ A).row i) = realGain (A.row i) := by
  funext j
  simp [embed, realGain, overQ]

theorem orthogonal {x : Fin N → ℝ} (ker : realMatrix T *ᵥ x = 0)
    {y : Fin N → ℚ} (mem : y ∈ rowSpace T) : x ⬝ᵥ embed y = 0 := by
  rw [rowSpace_eq_range] at mem
  obtain ⟨v, rfl⟩ := mem
  have cast : embed ((T.map (Int.castRingHom ℚ))ᵀ.mulVecLin v) =
      (realMatrix T)ᵀ *ᵥ embed v := by
    funext i
    simp [embed, realMatrix, mulVec, vecMul, dotProduct, mul_comm]
  rw [cast, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, ker, dotProduct_zero]

theorem regular {J : Type} [Fintype J] (A : Matrix J (Fin N) ℤ) (tu : A.IsTotallyUnimodular)
    (inside : ∀ j, realMatrix T *ᵥ realGain (A.row j) = 0)
    (span : ∀ x, realMatrix T *ᵥ x = 0 → ∀ y : Fin N → ℚ,
      (∀ j, realGain (A.row j) ⬝ᵥ embed y = 0) → x ⬝ᵥ embed y = 0) : Fits TUFamily T := by
  let e := (Fintype.equivFin J).symm
  let M := A.submatrix e id
  have eq : rowSpace M = dual (rowSpace T) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply mem_kernel.mpr
      rw [show ((M.map (Int.castRingHom ℚ)).row j) = (overQ A).row (e j) from rfl, embed_row]
      exact inside _
    intro z hz
    rw [← dual_dual (rowSpace M)]
    refine mem_dual.mpr fun y hy ↦ ?_
    rw [dotProduct_comm, ← dot_zero]
    refine span _ (mem_kernel.mp hz) y ?_
    intro j
    obtain ⟨k, rfl⟩ := e.surjective j
    rw [← embed_row, dot_zero]
    exact mem_dual.mp hy _ (Submodule.subset_span ⟨k, rfl⟩)
  change rho (rowSpace T) ≤ 1
  rw [← rho_dual, ← eq, rho_le_iff]
  exact (Binary.tu_lift (tu.submatrix e id)).1

end GroupOptimization.GeneralDeltaIP.Gain.PotentialRegular
