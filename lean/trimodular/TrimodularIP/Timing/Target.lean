import TrimodularIP.Timing.Orient

/-!
The square block and change of variables determined by the selected pivot.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Basis

open Matrix Finset Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine PrimeBasis
open scoped Classical

variable {n : ℕ} {p : ℤ} {B : Mat ℤ n n}

/-- The two possible output blocks at a nonsingular n by n minor. -/
def target (B : Mat ℤ n n) (h : |B.det| ≤ 3) (hb : B.det ≠ 0) : Mat ℤ n n :=
  if hu : |B.det| = 1 then 1
  else chosen |B.det| (hasEntry (by have := abs_pos.mpr hb; omega) (rfl : |B.det| = _))

theorem target_factor (h : |B.det| ≤ 3) (hb : B.det ≠ 0) :
    ∃ U : Mat ℤ n n, IsUnit U.det ∧ B * U = target B h hb := by
  unfold target
  split
  next hu =>
    have hb' : IsUnit B.det :=
      Int.isUnit_iff.mpr ((abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hu)
    exact ⟨B⁻¹,isUnit_of_mul_isUnit_left (show IsUnit (B⁻¹.det * B.det) by
      rw [← det_mul,nonsing_inv_mul _ hb',det_one]; exact isUnit_one),mul_nonsing_inv B hb'⟩
  next hu =>
    have hp : |B.det| = 2 ∨ |B.det| = 3 := by have := abs_pos.mpr hb; omega
    let e := hasEntry hp (rfl : |B.det| = _)
    have hi : residues B |B.det| (pivotRow e) (pivotCol e) ≠ 0 := pick_spec (pick_spec e)
    obtain ⟨hi,_,hk⟩ := row_spec hp rfl hi
    obtain ⟨C,hC,hB⟩ := PrimeBasis.factor hp rfl hi hk
    refine ⟨C⁻¹,?_,?_⟩
    · refine isUnit_of_mul_isUnit_left (show IsUnit (C⁻¹.det * C.det) from ?_)
      rw [← det_mul,nonsing_inv_mul _ hC,det_one]
      exact isUnit_one
    refine (congrArg (fun M ↦ M * C⁻¹) hB.symm).trans ?_
    rw [Matrix.mul_assoc,mul_nonsing_inv _ hC,mul_one]
    rfl

def basisChange (B : Mat ℤ n n) (h : |B.det| ≤ 3) (hb : B.det ≠ 0) : Mat ℤ n n :=
  (target_factor h hb).choose

theorem basisChange_spec (h : |B.det| ≤ 3) (hb : B.det ≠ 0) :
    IsUnit (basisChange B h hb).det ∧ B * basisChange B h hb = target B h hb :=
  (target_factor h hb).choose_spec

theorem basisChange_Q (h : |B.det| ≤ 3) (hb : B.det ≠ 0) :
    overQ (basisChange B h hb) = (overQ B)⁻¹ * overQ (target B h hb) := by
  have hb' : (overQ B).det ≠ 0 := by
    rw [← Lattice.Inverse.detCast]
    exact Int.cast_ne_zero.mpr hb
  have he : overQ B * overQ (basisChange B h hb) = overQ (target B h hb) := by
    rw [← (basisChange_spec h hb).2]
    exact (Certificates.castMM B _).symm
  rw [← he,← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb'),one_mul]

end GroupOptimization.TrimodularIP.Short.Basis
