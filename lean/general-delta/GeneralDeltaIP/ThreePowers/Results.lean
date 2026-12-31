import GeneralDeltaChallenges.ThreePowers
import GeneralDeltaIP.ActualSquare.Results
import GeneralDeltaIP.SignedReduction.Results
import GeneralDeltaIP.Saturation.Minors
import GeneralDeltaIP.Cap.Bounds
import Mathlib.Data.Nat.Prime.Basic

/-! # Exact signed incidence determinants and their normalized magnitudes -/

namespace GroupOptimization.GeneralDeltaIP.ThreeRead

open Matrix Module Actual Gain.Reading Cap Saturation

/-- The binary rank loss forces a divisor equal to the signed determinant bound. -/
theorem signedDet : SignedDet := by
  intro m A simple nz
  refine le_antisymm (squareBound A simple) (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) ?_)
  let U := Binary.rowSpace A
  have rows (i : Fin m) : (fun j ↦ (A i j : ZMod 2)) ∈ U :=
    Submodule.subset_span ⟨i,rfl⟩
  have dim := U.finrank_le
  rw [finrank_pi] at dim
  have dvd := pow_two_dvd_det A U rows (Nat.sub_add_cancel dim).le
  rw [rank_eq_finrank_span_row]
  simpa using! Int.natAbs_dvd_natAbs.mpr dvd

theorem powers : Powers := by
  intro N m A simple root
  have pres := presents_transpose A (readingRank (inverse A simple root).1 ℚ)
  have eq : readings ℚ A = Cap.rowSpace Aᵀ := by
    rw [Cap.rowSpace,transpose_map,row_transpose,readings]
  refine ⟨by simpa only [transpose_map,row_transpose] using pres.1,?_⟩
  rw [eq]
  intro d hd
  rw [pres.spectrum_eq] at hd
  obtain ⟨nz,I,rfl⟩ := hd
  have nonzero := (normalized_ne_zero_iff Aᵀ I).mp nz
  have dvd : normalized Aᵀ I ∣ magnitude Aᵀ I :=
    Dvd.intro_left _ (content_mul_normalized Aᵀ I)
  rw [magnitude,← transpose_submatrix,det_transpose] at nonzero dvd
  rw [signedDet (A.submatrix I id) (fun i ↦ simple (I i))
    (Int.natAbs_ne_zero.mp nonzero)] at dvd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  exact ⟨k,hk⟩

end GroupOptimization.GeneralDeltaIP.ThreeRead
