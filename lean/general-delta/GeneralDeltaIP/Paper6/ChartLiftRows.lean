import GeneralDeltaIP.Paper6.ChartLiftChain

/-! # Equality of affine classes before and after clearing the private columns -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Charts

open Matrix Function Polyhedra Binary PortMap PortMinor PortSign
open scoped Classical

variable {n p k d : ℕ} {V : Type} {T : Mat ℤ p n} {a b : Fin n → ℤ} {I : Fin p → Fin n}

theorem mul_member (T : Mat ℤ p n) (w : Fin p → ℤ) :
    rval (w ᵥ* T) ∈ Cap.rowSpace T := by
  rw [Cap.rowSpace_eq_range]
  refine ⟨rval w,funext fun i ↦ ?_⟩
  simp [rval,dotProduct,vecMul,mul_comm]

theorem mul_space (C : Mat ℤ d p) (T : Mat ℤ p n) :
    Cap.rowSpace (C * T) ≤ Cap.rowSpace T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact mul_member T (C i)

theorem private_space (hi : IsUnit (T.submatrix id I).det) :
    Cap.rowSpace (normT T I) = Cap.rowSpace T := by
  apply le_antisymm (mul_space ..)
  have h := mul_space (T.submatrix id I) (normT T I)
  rwa [mul_norm hi] at h

theorem row_adjust (hi : IsUnit (T.submatrix id I).det) (a : Fin n → ℤ) :
    rval a - rval (wipe T I a) ∈ Cap.rowSpace T := by
  rw [← private_space hi]
  have eq : rval a - rval (wipe T I a) =
      rval ((a ∘ I) ᵥ* normT T I) := by
    ext i
    simp [rval,wipe]
  rw [eq]
  exact mul_member (normT T I) (a ∘ I)

theorem fixed_values (hi : IsUnit (T.submatrix id I).det) (a b : Fin n → ℤ)
    (s t : ℚ) (w : Fin n → ℚ) :
    w - (s • rval a + t • rval b) ∈ Cap.rowSpace T ↔
    w - (s • rval (wipe T I a) + t • rval (wipe T I b)) ∈ Cap.rowSpace (normT T I) := by
  rw [private_space hi]
  let S := Cap.rowSpace T
  have mem := S.add_mem (S.smul_mem s (row_adjust hi a)) (S.smul_mem t (row_adjust hi b))
  rw [smul_sub,smul_sub] at mem
  constructor
  · intro h
    convert! S.add_mem h mem using 1
    abel
  intro h
  convert! S.sub_mem h mem using 1
  abel

theorem wipe_zero (T : Mat ℤ p n) (I : Fin p → Fin n) : wipe T I 0 = 0 := by
  change (0 : Fin n → ℤ) - (0 : Fin p → ℤ) ᵥ* normT T I = 0
  rw [zero_vecMul,sub_self]

theorem single_read (s : Fin 1 → ℚ) (a : Fin n → ℤ) :
    s ᵥ* rat (Matrix.of ![a]) = s 0 • rval a := by
  ext i
  simp [vecMul,dotProduct,rat,rval]

theorem pair_read (s : Fin 2 → ℚ) (a b : Fin n → ℤ) :
    s ᵥ* rat (Matrix.of ![a,b]) = s 0 • rval a + s 1 • rval b := by
  ext i
  simp [vecMul,dotProduct,rat,rval,Fin.sum_univ_two]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Charts
