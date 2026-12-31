import GeneralDeltaChallenges.OddPivot
import GeneralDeltaIP.OddChart.Basic

/-! # Reducing a rational coordinate chart with odd denominators -/

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open Finset Matrix Module Cap Saturation GroupConstrainedIP
open scoped Classical

variable {r n : ℕ}

private theorem den_one (q : ℚ) (hq : ¬ bad q) : (q.den : ZMod 2) = 1 := by
  apply (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1)
  intro zero
  apply hq
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (q.den : ℤ) 2).mp (by simpa using zero)
  exact_mod_cast dvd

private theorem reduce_row {L : Submodule ℚ (Fin n → ℚ)} (q : Fin n → ℚ)
    (mem : q ∈ L) (odd : ∀ j, ¬ bad (q j)) :
    (fun j ↦ (bit (q j) : ZMod 2)) ∈ modTwo L := by
  let d := fun j ↦ (q j).den
  let c := fun j ↦ ∏ t ∈ univ.erase j, d t
  let z := fun j ↦ (q j).num * (c j : ℤ)
  have clear : (fun j ↦ (z j : ℚ)) = ((∏ t, d t : ℕ) : ℚ) • q := by
    funext j
    have factor : ∏ t, d t = d j * c j :=
      (mul_prod_erase univ d (mem_univ j)).symm
    simp only [z,Pi.smul_apply,smul_eq_mul,factor,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    rw [mul_comm (d j : ℚ),mul_assoc,mul_comm (d j : ℚ),Rat.mul_den_eq_num,mul_comm]
  refine mem_modTwo.mpr ⟨z,clear.symm ▸ L.smul_mem _ mem,?_⟩
  funext j
  have one : (c j : ZMod 2) = 1 := by
    rw [show c j = ∏ t ∈ univ.erase j, d t from rfl,Nat.cast_prod]
    exact prod_eq_one fun t _ ↦ den_one _ (odd t)
  have two : (2 : ZMod 2) = 0 := by decide
  simp [z,one,bit,Int.emod_def,two]

theorem reduce_ok : Reduce := by
  intro r n H I validH odd
  have pres : Presents H (Cap.rowSpace H) := by
    refine ⟨(MinorBounds.independent_iff_square (overQ H)ᵀ).mpr ⟨I,?_⟩,rfl⟩
    rw [← transpose_submatrix,det_transpose]
    exact validH
  have base : (chart H I).submatrix id I = 1 := by
    rw [chart,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr validH)
  let B := reduce (chart H I)
  have units : B.submatrix id I = 1 := by
    ext i j
    change bit ((chart H I).submatrix id I i j) = _
    rw [base,Matrix.one_apply,Matrix.one_apply]
    split <;> decide
  have contentOdd : ¬ 2 ∣ content B := by
    intro dvd
    have := dvd.trans (content_dvd B I)
    simp [magnitude,units] at this
  have indep := binary_independent_of_odd_content contentOdd
  have eq : Binary.rowSpace B = modTwo (Cap.rowSpace H) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine reduce_row ((chart H I).row i) ?_ (odd i)
      rw [rowSpace_eq_range]
      exact ⟨((overQ H).submatrix id I)⁻¹ i,by rw [mulVecLin_apply,mulVec_transpose]; rfl⟩
    rw [Binary.rowSpace,finrank_span_eq_card indep,Fintype.card_fin,finrank_modTwo,pres.dim]
  refine ⟨base,units,eq,indep,(odd_normalized_iff_binary_basis pres I).mpr ?_⟩
  rw [← eq]
  apply OddChart.read_onto_of_rows
  intro i
  refine ⟨_,Submodule.subset_span ⟨i,rfl⟩,fun j ↦ ?_⟩
  change ((B.submatrix id I i j : ℤ) : ZMod 2) = _
  rw [units,Matrix.one_apply]
  split <;> simp

end GroupOptimization.GeneralDeltaIP.OddPivot
