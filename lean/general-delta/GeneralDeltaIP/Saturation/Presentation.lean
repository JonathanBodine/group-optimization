import GeneralDeltaIP.Cap.Presentation
import GeneralDeltaIP.Saturation.Basis

/-!
# Presentations with an odd maximal minor

Writing a lattice basis as rows gives independent reductions. A nonsingular
binary minor witnesses odd content, so dividing by the content cannot remove
any power of two.
-/

set_option autoImplicit false

open Module Matrix Submodule

namespace GroupOptimization.GeneralDeltaIP.Saturation

open Cap GroupConstrainedIP.MinorBounds

variable {ι : Type} [Fintype ι] {r : ℕ} {L : Submodule ℚ (ι → ℚ)}

/-- Use the same integer entries for a rational presentation and a binary basis. -/
theorem exists_simultaneous_presentation (L : Submodule ℚ (ι → ℚ)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Presents A L ∧
      LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).row ∧
      span (ZMod 2) (Set.range (A.map (Int.castRingHom (ZMod 2))).row) = modTwo L := by
  let b := finBasis ℤ (integralPoints L)
  let A := Matrix.of fun i j => (b i).val j
  have hq : (A.map (Int.castRingHom ℚ)).row = L.subtype ∘ rationalBasis b := by
    funext i j
    rw [Function.comp_apply, rationalBasis_apply]
    rfl
  have hb : (A.map (Int.castRingHom (ZMod 2))).row = (modTwo L).subtype ∘ binaryBasis b := by
    funext i j
    rw [Function.comp_apply, binaryBasis_apply]
    rfl
  refine ⟨_, A, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hq]
    exact (rationalBasis b).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr L.subtype_injective)
  · rw [rowSpace, hq, Set.range_comp, ← map_span, Basis.span_eq, map_subtype_top]
  · rw [hb]
    exact (binaryBasis b).linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr (modTwo L).subtype_injective)
  · rw [hb, Set.range_comp, ← map_span, Basis.span_eq, map_subtype_top]

theorem exists_odd_minor {A : Matrix (Fin r) ι ℤ}
    (hA : LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).row) :
    ∃ I, ¬ 2 ∣ magnitude A I := by
  obtain ⟨I, hI⟩ := (independent_iff_square (A.map (Int.castRingHom (ZMod 2)))ᵀ).mp hA
  rw [← transpose_submatrix, det_transpose] at hI
  have hcast : ((A.submatrix id I).det : ZMod 2) ≠ 0 := by
    rw [Int.cast_det]
    exact hI
  refine ⟨I, fun h => hcast ?_⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs]
  simpa [magnitude] using h

theorem exists_presentation_odd_content (L : Submodule ℚ (ι → ℚ)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Presents A L ∧ ¬ 2 ∣ content A := by
  obtain ⟨r, A, hA, hi, _⟩ := exists_simultaneous_presentation L
  obtain ⟨I, hI⟩ := exists_odd_minor hi
  exact ⟨r, A, hA, fun h => hI (h.trans (content_dvd A I))⟩

theorem pow_two_dvd_normalized {A : Matrix (Fin r) ι ℤ} (hA : ¬ 2 ∣ content A)
    (I : Fin r → ι) {d : ℕ} (hd : 2 ^ d ∣ magnitude A I) :
    2 ^ d ∣ normalized A I := by
  rw [← content_mul_normalized A I] at hd
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hA).pow_left d
  exact hc.dvd_of_dvd_mul_left hd

end GroupOptimization.GeneralDeltaIP.Saturation
