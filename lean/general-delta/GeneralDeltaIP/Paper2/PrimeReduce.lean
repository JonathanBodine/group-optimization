import GeneralDeltaIP.Paper2.ModP
import GeneralDeltaIP.OddChart.Basic

/-! # Reduction of an identity chart over the prime field -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.PrimeChart

open Finset Matrix Module Cap Saturation GroupConstrainedIP GroupSFM GroupSFM.Machine
open OddPivot Function
open scoped Classical

variable {r n p : ℕ} [Fact p.Prime]

theorem reduce_row {L : Submodule ℚ (Fin n → ℚ)} (q : Fin n → ℚ)
    (mem : q ∈ L) (good : ∀ j, ¬ p ∣ (q j).den) :
    (fun j ↦ residue p (q j)) ∈ modP p L := by
  let d := fun j ↦ (q j).den
  let c := fun j ↦ ∏ t ∈ univ.erase j, d t
  let z := fun j ↦ (q j).num * (c j : ℤ)
  have clear : (fun j ↦ (z j : ℚ)) = ((∏ t, d t : ℕ) : ℚ) • q := by
    funext j
    have factor : ∏ t, d t = d j * c j :=
      (mul_prod_erase univ d (mem_univ j)).symm
    simp only [z,Pi.smul_apply,smul_eq_mul,factor,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    rw [mul_comm (d j : ℚ),mul_assoc,mul_comm (d j : ℚ),Rat.mul_den_eq_num,mul_comm]
  have nz (i) : (d i : ZMod p) ≠ 0 := fun h ↦
    good i ((ZMod.natCast_eq_zero_iff (d i) p).mp h)
  have hz : (fun i ↦ (z i : ZMod p)) ∈ modP p L :=
    ⟨z,mem_integralPoints.mpr (clear.symm ▸ L.smul_mem _ mem),rfl⟩
  have hn : ((∏ i, d i : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ nz i
  apply ((modP p L).smul_mem_iff hn).mp
  convert hz using 1
  funext j
  have factor : ∏ t, d t = d j * c j :=
    (mul_prod_erase univ d (mem_univ j)).symm
  simp only [z,Pi.smul_apply,smul_eq_mul,factor,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,residue]
  change (d j : ZMod p) * c j * ((q j).num * (d j : ZMod p)⁻¹) = _
  calc
    _ = (q j).num * (c j : ZMod p) * ((d j : ZMod p) * (d j : ZMod p)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (nz j), mul_one]

theorem reduce_ok (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n)
    (validH : valid H I) (good : ∀ i j, ¬ p ∣ (chart H I i j).den) :
    correct H p (.pair (indices I) (matrix (chart H I))) := by
  have pres : Presents H (Cap.rowSpace H) := by
    refine ⟨(MinorBounds.independent_iff_square (overQ H)ᵀ).mpr ⟨I,?_⟩,rfl⟩
    rw [← transpose_submatrix,det_transpose]
    exact validH
  have base : (chart H I).submatrix id I = 1 := by
    rw [chart,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr validH)
  refine ⟨I,rfl,validH,base,fun i j ↦
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (good i j),?_⟩
  let B := (chart H I).map (residue p)
  have units : B.submatrix id I = 1 := by
    ext i j
    change residue p ((chart H I).submatrix id I i j) = _
    rw [base,Matrix.one_apply,Matrix.one_apply]
    split <;> simp [residue]
  have indep : LinearIndependent (ZMod p) B.row := by
    apply (MinorBounds.independent_iff_square Bᵀ).mpr
    refine ⟨I,?_⟩
    rw [← transpose_submatrix,det_transpose,units,det_one]
    exact one_ne_zero
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine reduce_row ((chart H I).row i) ?_ (good i)
    rw [rowSpace_eq_range]
    exact ⟨((overQ H).submatrix id I)⁻¹ i,by rw [mulVecLin_apply,mulVec_transpose]; rfl⟩
  rw [finrank_span_eq_card indep, Fintype.card_fin, finrank_modP, pres.dim]

end GroupOptimization.GeneralDeltaIP.Paper.S2.PrimeChart
