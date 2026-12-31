import GeneralDeltaChallenges.Regularity
import GeneralDeltaIP.Cap.Invariance
import GeneralDeltaIP.Saturation.Presentation

/-!
# Odd normalized coordinates detect binary bases

On a presentation with odd content, the given rows already generate the
saturated reduction. Changing to such a presentation then identifies every
odd normalized minor of an arbitrary presentation with a binary basis.
-/

set_option autoImplicit false

open Module Matrix Submodule

namespace GroupOptimization.GeneralDeltaIP.Saturation

open Cap GroupConstrainedIP.MinorBounds

variable {ι : Type} [Fintype ι] {r : ℕ} {L : Submodule ℚ (ι → ℚ)}
  {A : Matrix (Fin r) ι ℤ}

omit [Fintype ι] in
theorem odd_magnitude_iff (A : Matrix (Fin r) ι ℤ) (I : Fin r → ι) :
    (¬ 2 ∣ magnitude A I) ↔
      ((A.map (Int.castRingHom (ZMod 2))).submatrix id I).det ≠ 0 := by
  have he : ((A.submatrix id I).det : ZMod 2) =
      ((A.map (Int.castRingHom (ZMod 2))).submatrix id I).det := by
    rw [Int.cast_det]
    rfl
  rw [← he, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs]
  simp [magnitude]

theorem binary_independent_of_odd_content (hc : ¬ 2 ∣ content A) :
    LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).row := by
  apply (independent_iff_square (A.map (Int.castRingHom (ZMod 2)))ᵀ).mpr
  by_contra hn
  apply hc
  apply Finset.dvd_gcd
  intro I _
  by_contra hi
  exact hn ⟨I, by rw [← transpose_submatrix, det_transpose]; exact (odd_magnitude_iff A I).mp hi⟩

theorem rowSpace_eq_modTwo_of_odd_content (hA : Presents A L) (hc : ¬ 2 ∣ content A) :
    Binary.rowSpace A = modTwo L := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine mem_modTwo.mpr ⟨A i, ?_, rfl⟩
    rw [← hA.2]
    exact subset_span ⟨i, rfl⟩
  · rw [Binary.rowSpace, finrank_span_eq_card (binary_independent_of_odd_content hc),
      Fintype.card_fin, finrank_modTwo, hA.dim]

theorem odd_normalized_iff_binary_basis (hA : Presents A L) (I : Fin r → ι) :
    (¬ 2 ∣ normalized A I) ↔
      (modTwo L).map (LinearMap.funLeft (ZMod 2) (ZMod 2) I) = ⊤ := by
  obtain ⟨s, B, hB, hc⟩ := exists_presentation_odd_content L
  have he : s = r := hB.dim.symm.trans hA.dim
  subst s
  have hd : 2 ∣ normalized B I ↔ 2 ∣ magnitude B I := by
    rw [← content_mul_normalized B I, Nat.prime_two.dvd_mul, or_iff_right hc]
  rw [hA.normalized_eq hB, hd, odd_magnitude_iff, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
    ← rowSpace_eq_modTwo_of_odd_content hB hc, Binary.rowSpace, Submodule.map_span,
    ← Set.range_comp]
  let T := span (ZMod 2) (Set.range ((B.map (Int.castRingHom (ZMod 2))).submatrix id I).row)
  change r = finrank (ZMod 2) T ↔ T = ⊤
  constructor
  · intro h
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top, finrank_pi, Fintype.card_fin]
    exact h.symm
  · intro h
    rw [h, finrank_top, finrank_pi, Fintype.card_fin]

end GroupOptimization.GeneralDeltaIP.Saturation
