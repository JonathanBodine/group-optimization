import GeneralDeltaChallenges.Spectral
import GeneralDeltaIP.Cap.Descent

/-! # Primitive spectra and cardinality

Fixing the largest value on the opposite shore embeds the child's spectrum
in the parent by multiplication. If that embedding is onto, its multiplier
divides every normalized full minor and therefore equals one.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Cap

open Binary

variable {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)}

/-- Gcd normalization leaves no nontrivial common divisor. -/
theorem eq_one_of_dvd_spectrum {d : ℕ} (h : ∀ x ∈ spectrum L, d ∣ x) : d = 1 := by
  obtain ⟨A, hA⟩ := exists_presentation L
  have hd : content A * d ∣ content A := by
    apply Finset.dvd_gcd
    intro I _
    rw [← content_mul_normalized A I]
    apply mul_dvd_mul_left
    by_cases hz : normalized A I = 0
    · rw [hz]
      exact dvd_zero _
    · exact h _ (hA.spectrum_eq.symm ▸ (show normalized A I ∈ matrixSpectrum A from
        ⟨hz, I, rfl⟩))
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_left hA.content_pos
    (by simpa only [mul_one] using hd : content A * d ∣ content A * 1))

theorem rho_eq_one_of_spectrumCard_le_one (h : spectrumCard L ≤ 1) : rho L = 1 := by
  apply eq_one_of_dvd_spectrum (L := L)
  intro x hx
  exact dvd_of_eq ((Set.ncard_le_one (spectrum_finite L)).mp h _ (rho_mem_spectrum L) x hx)

theorem spectrumCard_pos (L : Submodule ℚ (ι → ℚ)) : 0 < spectrumCard L :=
  (Set.ncard_pos (spectrum_finite L)).mpr (spectrum_nonempty L)

variable (L) (S : Set ι) [Fintype S]

private theorem section_image :
    ∃ d : ℕ, ((fun x ↦ d * x) '' spectrum (sectionSpace L S)) ⊆ spectrum L ∧
      ((fun x ↦ d * x) '' spectrum (sectionSpace L S)).ncard =
        spectrumCard (sectionSpace L S) := by
  classical
  obtain ⟨m, hm, h⟩ := spectrum_cut L S
  refine ⟨m * rho (project L Sᶜ), Set.image_subset_iff.mpr ?_, ?_⟩
  · exact fun x hx ↦ h _ (rho_mem_spectrum _) _ hx
  · exact Set.ncard_image_of_injective _
      (fun _ _ he ↦ Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm (rho_pos _)) he)

theorem spectrumCard_section_le : spectrumCard (sectionSpace L S) ≤ spectrumCard L := by
  obtain ⟨_, h, he⟩ := section_image L S
  exact he.symm.trans_le (Set.ncard_le_ncard h (spectrum_finite L))

theorem spectrum_eq_of_section_card_eq (h : spectrumCard (sectionSpace L S) = spectrumCard L) :
    spectrum (sectionSpace L S) = spectrum L := by
  obtain ⟨d, hs, he⟩ := section_image L S
  have him := Set.eq_of_subset_of_ncard_le hs (he.trans h).symm.le (spectrum_finite L)
  have hd : d = 1 := by
    apply eq_one_of_dvd_spectrum (L := L)
    rw [← him]
    rintro _ ⟨x, _, rfl⟩
    exact dvd_mul_right _ _
  simpa only [hd, one_mul, Set.image_id'] using him

theorem spectrumCard_project_le : spectrumCard (project L S) ≤ spectrumCard L := by
  have h := spectrumCard_section_le (dual L) S
  unfold spectrumCard at *
  rwa [← dual_project, spectrum_dual, spectrum_dual] at h

theorem spectrum_eq_of_project_card_eq (h : spectrumCard (project L S) = spectrumCard L) :
    spectrum (project L S) = spectrum L := by
  have he := spectrum_eq_of_section_card_eq (dual L) S (by
    unfold spectrumCard
    rw [← dual_project, spectrum_dual, spectrum_dual]
    exact h)
  rwa [← dual_project, spectrum_dual, spectrum_dual] at he

theorem spectrumCard_project_lt_of_rho_lt (h : rho (project L S) < rho L) :
    spectrumCard (project L S) < spectrumCard L :=
  (spectrumCard_project_le L S).lt_of_ne fun he ↦
    h.ne (congrArg sSup (spectrum_eq_of_project_card_eq L S he))

theorem spectrumCard_section_lt_of_rho_lt (h : rho (sectionSpace L S) < rho L) :
    spectrumCard (sectionSpace L S) < spectrumCard L :=
  (spectrumCard_section_le L S).lt_of_ne fun he ↦
    h.ne (congrArg sSup (spectrum_eq_of_section_card_eq L S he))

end GroupOptimization.GeneralDeltaIP.Cap
