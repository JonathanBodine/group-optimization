import GeneralDeltaChallenges.IntegralKernel
import GeneralDeltaIP.BoxRound.Results
import GeneralDeltaIP.Nested.Primitive
import GeneralDeltaIP.PotentialRegular.Dual
import GeneralDeltaIP.Saturation.Regular
import GeneralDeltaIP.ThinTransport.Results

/-! # Box integrality characterizes cap one

On any nonsingular coordinate minor of a lattice basis of the kernel,
the rational kernel realizes the unit vectors. Rounding fixes those
coordinates, so the same minor has an integral left inverse.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Matrix Module Gain Cap Saturation Intersection
open Binary (dual)

variable {N h r : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

private theorem lift (box : IntegralBox T)
    (b : Basis (Fin r) ℤ (integralPoints (dual (rowSpace T))))
    (I : Fin r → Fin N) (nz : magnitude (rows b) I ≠ 0) (i : Fin r) :
    ∃ y : integralPoints (dual (rowSpace T)), ∀ j,
      y.val (I j) = (1 : Matrix (Fin r) (Fin r) ℤ) i j := by
  let M := (rows b).map (Int.castRingHom ℚ)
  let P := M.submatrix id I
  have hp : IsUnit P.det := by
    have cast : (((rows b).submatrix id I).det : ℚ) = P.det := by
      rw [Int.cast_det]
      rfl
    rw [isUnit_iff_ne_zero,← cast]
    exact Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp nz)
  let A := P⁻¹ * M
  have pivot : A.submatrix id I = 1 := by
    rw [show A = P⁻¹ * M from rfl,submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id]
    exact nonsing_inv_mul P hp
  have mem : A.row i ∈ dual (rowSpace T) := by
    rw [← (presents_rows b).2,rowSpace_eq_range]
    exact ⟨P⁻¹ i,by rw [mulVecLin_apply,mulVec_transpose]; rfl⟩
  obtain ⟨y,hy,bounds⟩ := box _ (PotentialRegular.mem_kernel.mp mem)
  have inside : y ∈ integralPoints (dual (rowSpace T)) := by
    rw [mem_integralPoints,dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply]
    funext j
    refine ((Int.castRingHom ℚ).map_mulVec T y j).symm.trans ?_
    simp [hy]
  refine ⟨⟨y,inside⟩,fun j ↦ ?_⟩
  have point : PotentialRegular.embed (A.row i) (I j) =
      ((1 : Matrix (Fin r) (Fin r) ℤ) i j : ℝ) := by
    change (A.submatrix id I i j : ℝ) = _
    rw [pivot]
    by_cases e : i = j <;> simp [Matrix.one_apply,e]
  have bound := bounds (I j)
  rw [point,Int.floor_intCast,Int.ceil_intCast] at bound
  exact le_antisymm bound.2 bound.1

private theorem minor (box : IntegralBox T)
    (b : Basis (Fin r) ℤ (integralPoints (dual (rowSpace T))))
    (I : Fin r → Fin N) : magnitude (rows b) I ≤ 1 := by
  by_cases nz : magnitude (rows b) I = 0
  · exact nz.trans_le (Nat.zero_le _)
  choose y hy using lift box b I nz
  let C := Matrix.of fun i j ↦ b.repr (y i) j
  have eq : C * (rows b).submatrix id I = 1 := by
    ext i j
    rw [← hy i j]
    have he := congrArg (integralPoints (dual (rowSpace T))).subtype (b.sum_repr (y i))
    rw [map_sum] at he
    simpa [Matrix.mul_apply,C,rows,Finset.sum_apply] using congrFun he (I j)
  have det := congrArg Matrix.det eq
  rw [det_mul,det_one] at det
  have unit : IsUnit ((rows b).submatrix id I).det :=
    ⟨⟨_,C.det,(mul_comm _ _).trans det,det⟩,rfl⟩
  exact (Int.natAbs_of_isUnit unit).le

private theorem regular (box : IntegralBox T) : Fits TUFamily T := by
  let b := finBasis ℤ (integralPoints (dual (rowSpace T)))
  change rho (rowSpace T) ≤ 1
  rw [← rho_dual,rho_le_iff,(presents_rows b).atMost_iff]
  exact fun I ↦ (Nat.div_le_self _ _).trans (minor box b I)

private theorem round (fit : Fits TUFamily T) : IntegralBox T := by
  obtain ⟨_,U,_,pres,tu,_⟩ := exists_tu_presentation_of_atMost_one
    (L := rowSpace T) (rho_le_iff.mp fit)
  intro x hx
  obtain ⟨y,hy,err⟩ := round_kernel tu pres.1 x (real_kernel_mono pres.2.le hx)
  refine ⟨y,int_combined_kernel_mono (pres.2.ge.trans le_sup_left) hy hy,fun i ↦ ?_⟩
  have h := abs_lt.mp (err i)
  constructor
  · apply Int.lt_add_one_iff.mp
    exact_mod_cast (show (⌊x i⌋ : ℝ) < y i + 1 by linarith [Int.floor_le (x i)])
  apply Int.lt_add_one_iff.mp
  exact_mod_cast (show (y i : ℝ) < ⌈x i⌉ + 1 by linarith [Int.le_ceil (x i)])

theorem integralKernel : IntegralKernel := fun _ ↦ ⟨regular,round⟩

end GroupOptimization.GeneralDeltaIP.Terrain
