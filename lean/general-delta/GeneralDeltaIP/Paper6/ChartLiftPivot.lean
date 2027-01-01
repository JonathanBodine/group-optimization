import GeneralDeltaChallenges.Paper6ChartLift
import GeneralDeltaIP.PortReader.Results
import GeneralDeltaIP.PortIntegral.Results
import GeneralDeltaIP.Saturation.Chart
import GroupOptimization.TU.Basic

/-! # Choosing a private basis and changing coordinates -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Charts

open Matrix Function Polyhedra Binary PortMap PortMinor PortSign
open scoped Classical

variable {n p k d : ℕ} {V : Type} {T : Mat ℤ p n} {a b : Fin n → ℤ} {I : Fin p → Fin n}

open GroupConstrainedIP.MinorBounds

theorem square_iff :
    LinearIndependent ℚ (rat T).row ↔ ∃ I : Fin p → Fin n, (T.submatrix id I).det ≠ 0 := by
  change LinearIndependent ℚ (rat T)ᵀ.col ↔ _
  rw [independent_iff_square]
  apply exists_congr
  intro I
  rw [← transpose_submatrix,det_transpose]
  change ((T.submatrix id I).map fun z ↦ (z : ℚ)).det ≠ 0 ↔ _
  rw [← Int.cast_det,Int.cast_ne_zero]

theorem unit_square {L : Type} {M : Matrix (Fin p) L ℤ}
    (tu : M.IsTotallyUnimodular) (J : Fin p → L)
    (nz : (M.submatrix id J).det ≠ 0) : IsUnit (M.submatrix id J).det := by
  apply Int.isUnit_iff_natAbs_eq.mpr
  refine le_antisymm ?_ (Int.natAbs_pos.mpr nz)
  obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin p) id J
  rw [← hs]
  cases s <;> decide

/-- A factorization on the physical columns suffices to certify that the
pivot is nonsingular, and that the new physical rows are independent. -/
theorem factor_full {T' : Mat ℤ p n} {C : Mat ℤ p p}
    (full : LinearIndependent ℚ (rat T).row) (eq : C * T' = T) :
    C.det ≠ 0 ∧ LinearIndependent ℚ (rat T').row := by
  obtain ⟨I,nz⟩ := square_iff.mp full
  rw [← eq,submatrix_mul _ _ _ id _ bijective_id,submatrix_id_id,det_mul] at nz
  exact ⟨left_ne_zero_of_mul nz,square_iff.mpr ⟨I,right_ne_zero_of_mul nz⟩⟩

theorem factor_tu {L : Type} {M N : Matrix (Fin p) L ℤ} (tu : M.IsTotallyUnimodular)
    (J : Fin p → L) (nz : (M.submatrix id J).det ≠ 0) (eq : M.submatrix id J * N = M) :
    N.IsTotallyUnimodular := by
  let C := M.submatrix id J
  have basis := unit_square tu J nz
  have whole : (C.fromCols M).IsTotallyUnimodular := by
    have same : C.fromCols M = M.submatrix id (Sum.elim J id) := by
      ext i (j|j) <;> rfl
    rw [same]
    exact tu.submatrix _ _
  have out := tu_basis_coordinates C M whole basis
  rw [show M = C * N from eq.symm,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ basis,Matrix.one_mul] at out
  exact out

def normT (T : Mat ℤ p n) (I : Fin p → Fin n) := (T.submatrix id I)⁻¹ * T

def wipe (T : Mat ℤ p n) (I : Fin p → Fin n) (a : Fin n → ℤ) :=
  a - (a ∘ I) ᵥ* normT T I

theorem columns (hi : IsUnit (T.submatrix id I).det) :
    (normT T I).submatrix id I = 1 := by
  rw [normT,submatrix_mul _ _ _ id _ bijective_id,submatrix_id_id,nonsing_inv_mul _ hi]

theorem mul_norm (hi : IsUnit (T.submatrix id I).det) :
    T.submatrix id I * normT T I = T := by
  rw [normT,← Matrix.mul_assoc,mul_nonsing_inv _ hi,Matrix.one_mul]

theorem wiped (hi : IsUnit (T.submatrix id I).det) (a : Fin n → ℤ) (i) :
    wipe T I a (I i) = 0 := by
  have e : ((a ∘ I) ᵥ* normT T I) ∘ I = a ∘ I := by
    change (a ∘ I) ᵥ* (normT T I).submatrix id I = _
    rw [columns hi,vecMul_one]
  exact sub_eq_zero.mpr (congrFun e i).symm

theorem complete (hi : IsUnit (T.submatrix id I).det) :
    ∃ (k : ℕ) (e : Fin p ⊕ Fin k ≃ Fin n), e ∘ Sum.inl = I := by
  have inj : Injective I := by
    intro i j eq
    by_contra ne
    have h : (1 : Mat ℤ p p) i i = (1 : Mat ℤ p p) i j := by
      rw [← columns hi]
      exact congrArg (normT T I i) eq
    simp [ne] at h
  let S := Set.range I
  let e := Fintype.equivFin ↥(Sᶜ)
  exact ⟨_,(Equiv.sumCongr (Equiv.ofInjective I inj) e.symm).trans
    (Equiv.sumCompl (fun i ↦ i ∈ S)),rfl⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Charts
