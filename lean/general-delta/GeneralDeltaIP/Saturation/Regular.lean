import GeneralDeltaIP.Cap.Bounds
import GeneralDeltaIP.Saturation.Chart
import GeneralDeltaIP.Saturation.OddMinor

/-!
# Cap one gives a totally unimodular presentation

Pivot over the rationals on any nonsingular full minor. Every full minor of
the new chart is a ratio with numerator zero or of the same absolute value
as the denominator. Completing partial minors proves total unimodularity,
so the chart is integral and its identity columns certify odd content.
-/

set_option autoImplicit false

open Matrix Module Submodule

namespace GroupOptimization.GeneralDeltaIP.Saturation

open Cap GroupConstrainedIP.MinorBounds

variable {ι : Type} [Fintype ι] {r : ℕ} {L : Submodule ℚ (ι → ℚ)}
  {A : Matrix (Fin r) ι ℤ}

private theorem magnitude_eq_of_atMost_one (hA : Presents A L) (hL : AtMost L 1)
    {I : Fin r → ι} (hI : magnitude A I ≠ 0) : magnitude A I = content A := by
  have hn := (normalized_ne_zero_iff A I).mpr hI
  have hu := hA.atMost_iff.mp hL I
  rw [← content_mul_normalized A I, show normalized A I = 1 by omega, mul_one]

private theorem chart_sign (hA : Presents A L) (hL : AtMost L 1)
    {I : Fin r → ι} (hI : magnitude A I ≠ 0) (J : Fin r → ι) (a : ℚ)
    (ha : a * (A.submatrix id I).det = (A.submatrix id J).det) :
    a ∈ Set.range SignType.cast := by
  have hn : ((A.submatrix id I).det : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hI)
  by_cases hj : magnitude A J = 0
  · have hz := Int.natAbs_eq_zero.mp hj
    rw [hz, Int.cast_zero] at ha
    exact ⟨0, (eq_zero_of_ne_zero_of_mul_right_eq_zero hn ha).symm⟩
  have habs := (magnitude_eq_of_atMost_one hA hL hj).trans
    (magnitude_eq_of_atMost_one hA hL hI).symm
  rcases Int.natAbs_eq_natAbs_iff.mp habs with he | he
  · refine ⟨1, mul_right_cancel₀ hn ?_⟩
    rw [ha, he]
    simp
  · refine ⟨-1, mul_right_cancel₀ hn ?_⟩
    rw [ha, he]
    simp

/-- Normalize on a chosen nonsingular minor, without assuming the given
integer rows generate the full lattice. -/
theorem exists_rational_tu_chart (hA : Presents A L) (hL : AtMost L 1)
    {I : Fin r → ι} (hI : magnitude A I ≠ 0) :
    ∃ T : Matrix (Fin r) ι ℚ, T.IsTotallyUnimodular ∧ T.submatrix id I = 1 ∧
      ∀ i, T.row i ∈ L := by
  let M := A.map (Int.castRingHom ℚ)
  let P := M.submatrix id I
  have hd (J : Fin r → ι) : ((A.submatrix id J).det : ℚ) = (M.submatrix id J).det := by
    rw [Int.cast_det]
    rfl
  have hp : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, ← hd I]
    exact Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hI)
  let T := P⁻¹ * M
  have ht : T.submatrix id I = 1 := by
    rw [show T = P⁻¹ * M from rfl, submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id]
    exact nonsing_inv_mul P hp
  refine ⟨T, isTotallyUnimodular_of_identity ht ?_, ht, ?_⟩
  · intro J
    apply chart_sign hA hL hI J
    have he := congrArg Matrix.det ht
    unfold T at he ⊢
    rw [hd I, hd J, submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id, det_mul, mul_right_comm]
    rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id, det_mul,
      det_one] at he
    rw [he, one_mul]
  · intro i
    rw [← hA.2, rowSpace_eq_range]
    exact ⟨P⁻¹ i, by rw [mulVecLin_apply, mulVec_transpose]; rfl⟩

omit [Fintype ι] in
theorem integral_of_rational_tu {T : Matrix (Fin r) ι ℚ} (hT : T.IsTotallyUnimodular) :
    ∃ B : Matrix (Fin r) ι ℤ, B.IsTotallyUnimodular ∧ B.map (Int.castRingHom ℚ) = T := by
  choose s hs using fun i j => hT.apply i j
  let B : Matrix (Fin r) ι ℤ := Matrix.of fun i j => (s i j : ℤ)
  have hb : B.map (Int.castRingHom ℚ) = T := by
    ext i j
    change (((s i j : ℤ)) : ℚ) = T i j
    rw [SignType.intCast_cast]
    exact hs i j
  refine ⟨B, ?_, hb⟩
  rw [isTotallyUnimodular_iff]
  intro k f g
  obtain ⟨u, hu⟩ := (isTotallyUnimodular_iff T).mp hT k f g
  refine ⟨u, Int.cast_injective (α := ℚ) ?_⟩
  rw [SignType.intCast_cast, Int.cast_det]
  rw [← hb] at hu
  exact hu

theorem exists_tu_presentation_of_atMost_one (hL : AtMost L 1) :
    ∃ (r : ℕ) (B : Matrix (Fin r) ι ℤ) (I : Fin r → ι),
      Presents B L ∧ B.IsTotallyUnimodular ∧ B.submatrix id I = 1 := by
  obtain ⟨A, hA⟩ := exists_presentation L
  obtain ⟨I, hI⟩ := hA.exists_ne_zero
  obtain ⟨T, hT, hti, ht⟩ := exists_rational_tu_chart hA hL hI
  obtain ⟨B, hb, he⟩ := integral_of_rational_tu hT
  subst T
  have hi : LinearIndependent ℚ (B.map (Int.castRingHom ℚ)).row := by
    apply (independent_iff_square (B.map (Int.castRingHom ℚ))ᵀ).mpr
    exact ⟨I, by rw [← transpose_submatrix, det_transpose, hti, det_one]; exact one_ne_zero⟩
  refine ⟨_, B, I, ⟨hi, ?_⟩, hb, ?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ht i
    · rw [rowSpace, finrank_span_eq_card hi, Fintype.card_fin]
  · ext i j
    apply Int.cast_injective (α := ℚ)
    have h := congrArg (fun X => X i j) hti
    simpa [Matrix.one_apply] using h

theorem regular_modTwo_of_atMost_one (hL : AtMost L 1) : Binary.Regular (modTwo L) := by
  obtain ⟨r, B, I, hb, ht, hi⟩ := exists_tu_presentation_of_atMost_one hL
  refine ⟨r, B, ht, rowSpace_eq_modTwo_of_odd_content hb ?_⟩
  intro h
  have hd := h.trans (content_dvd B I)
  simp [magnitude, hi] at hd

end GroupOptimization.GeneralDeltaIP.Saturation
