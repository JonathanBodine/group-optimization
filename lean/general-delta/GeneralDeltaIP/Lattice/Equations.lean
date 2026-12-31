import GeneralDeltaIP.Lattice.Minors
import GeneralDeltaIP.Cap.Duality

/-!
# Equations in the original row coordinates

Any integral presentation of the rational kernel works. Its complementary
normalized coordinates are exactly the unnormalized minors of the primitive
factor. For every integral solution of the equations the left inverse gives
integral coordinates in that factor.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Lattice

open Matrix Cap GroupConstrainedIP.MinorBounds

variable {k m n Δ : ℕ} {C : Matrix (Fin m) (Fin n) ℤ} {H : Matrix (Fin k) (Fin m) ℤ}

theorem equations_eq_dual (C : Matrix (Fin m) (Fin n) ℤ) :
    equations C = Binary.dual (rowSpace Cᵀ) := by
  rw [dual_rowSpace, transpose_map, equations]

theorem finrank_equations (hr : (C.map (Int.castRingHom ℚ)).rank = n) :
    Module.finrank ℚ (equations C) = m - n := by
  rw [equations_eq_dual, Binary.finrank_dual, (presents_transpose C hr).dim, Fintype.card_fin]

theorem exists_equations (hr : (C.map (Int.castRingHom ℚ)).rank = n) :
    ∃ H : Matrix (Fin (m - n)) (Fin m) ℤ, Presents H (equations C) := by
  have ex := exists_presentation (equations C)
  rwa [finrank_equations hr] at ex

theorem equations_atMost (hr : (C.map (Int.castRingHom ℚ)).rank = n)
    (h : ∀ I : Fin n → Fin m, (C.submatrix I id).det.natAbs ≤ Δ) :
    AtMost (equations C) (Δ / content Cᵀ) := by
  rw [equations_eq_dual, atMost_dual_iff, (presents_transpose C hr).atMost_iff]
  intro I
  rw [normalized, magnitude_transpose]
  exact Nat.div_le_div_right (h I)

theorem equations_iff (hH : Presents H (equations C)) (z : Fin m → ℤ) :
    H *ᵥ z = 0 ↔ (fun i ↦ (z i : ℚ)) ∈ LinearMap.range (C.map (Int.castRingHom ℚ)).mulVecLin := by
  have he : Binary.dual (rowSpace H) = LinearMap.range (C.map (Int.castRingHom ℚ)).mulVecLin := by
    rw [hH.2, equations_eq_dual, Binary.dual_dual, rowSpace_eq_range,
      transpose_map, transpose_transpose]
  rw [← he, dual_rowSpace, LinearMap.mem_ker, mulVecLin_apply]
  have hcast : (fun i ↦ ((H *ᵥ z) i : ℚ)) =
      H.map (Int.castRingHom ℚ) *ᵥ (fun i ↦ (z i : ℚ)) :=
    funext ((Int.castRingHom ℚ).map_mulVec H z)
  rw [← hcast]
  simp [funext_iff]

theorem equations_mulVec (hH : Presents H (equations C)) (v : Fin n → ℤ) :
    H *ᵥ (C *ᵥ v) = 0 := by
  rw [equations_iff hH]
  exact ⟨fun i ↦ (v i : ℚ), (funext ((Int.castRingHom ℚ).map_mulVec C v)).symm⟩

namespace Factorization

variable (F : Factorization C)

theorem normalized_complementary (hr : (C.map (Int.castRingHom ℚ)).rank = n)
    (hH : Presents H (equations C)) (e : Split (Fin m) n k) :
    normalized H (right e) = (F.T.submatrix (left e) id).det.natAbs := by
  rw [equations_eq_dual] at hH
  rw [F.minor_eq, (presents_transpose C hr).normalized_complementary hH e]

theorem projector : F.T * F.L * C = C := by
  rw [Matrix.mul_assoc, ← F.recoverBasis, ← F.product]

/-- The projector fixes every integral solution, even before imposing the group test. -/
theorem fixed_of_equations (hH : Presents H (equations C)) {z : Fin m → ℤ}
    (hz : H *ᵥ z = 0) : F.T *ᵥ (F.L *ᵥ z) = z := by
  obtain ⟨v, hv⟩ := (equations_iff hH z).mp hz
  rw [mulVecLin_apply] at hv
  rw [mulVec_mulVec]
  ext i
  apply Int.cast_injective (α := ℚ)
  refine ((Int.castRingHom ℚ).map_mulVec (F.T * F.L) z i).trans ?_
  change ((F.T * F.L).map (Int.castRingHom ℚ) *ᵥ (fun j ↦ (z j : ℚ))) i = (z i : ℚ)
  rw [← hv, mulVec_mulVec, ← Matrix.map_mul, F.projector]
  exact congrFun hv i

end Factorization

end GroupOptimization.GeneralDeltaIP.Lattice
