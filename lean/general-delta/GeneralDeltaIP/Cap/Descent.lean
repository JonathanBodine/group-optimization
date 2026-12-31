import GeneralDeltaIP.Cap.Cut
import GeneralDeltaIP.Cap.Duality

/-!
# Cap descent under projection and section

For a cut with projected side `Sᶜ` and section side `S`, the spectrum of
the original space contains a common positive multiple of every product
of entries of the two smaller spectra. In particular the two caps have
product at most the original cap (fact e001c5d5dcba9a11).
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Cap

open Matrix Binary

variable {ι : Type} [Fintype ι] {r p q D : ℕ} {S : Set ι}
variable [Fintype S] [Fintype ↥(Sᶜ : Set ι)]
variable {L : Submodule ℚ (ι → ℚ)}
variable {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin p) ↥(Sᶜ : Set ι) ℤ}
variable {C : Matrix (Fin q) S ℤ}

/-- The multiplier from normalized coordinates works simultaneously
for all pairs of spectral values. -/
theorem Presents.spectrum_cut_multiple (hA : Presents A L) (hB : Presents B (project L Sᶜ))
    (hC : Presents C (sectionSpace L S)) (e : (Fin p ⊕ Fin q) ≃ Fin r)
    {d : ℕ} (hd : ∀ I J, d ∣ normalized A (cutList (S := S) e I J)) :
    ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ ∀ x ∈ spectrum (project L Sᶜ),
      ∀ y ∈ spectrum (sectionSpace L S), m * x * y ∈ spectrum L := by
  obtain ⟨m, hm, hd', hh⟩ := hA.normalized_cut_multiple hB hC e hd
  refine ⟨m, hm, hd', ?_⟩
  rw [hA.spectrum_eq, hB.spectrum_eq, hC.spectrum_eq]
  rintro _ ⟨hi, I, rfl⟩ _ ⟨hj, J, rfl⟩
  exact ⟨mul_ne_zero (mul_ne_zero hm.ne' hi) hj, cutList e I J, hh I J⟩

/-- A common divisor of the selected normalized minors contributes an
additional factor in the cap bound. -/
theorem Presents.rho_cut_le_of_dvd (hA : Presents A L) (hB : Presents B (project L Sᶜ))
    (hC : Presents C (sectionSpace L S)) (e : (Fin p ⊕ Fin q) ≃ Fin r)
    {d : ℕ} (hd : ∀ I J, d ∣ normalized A (cutList (S := S) e I J)) :
    d * rho (project L Sᶜ) * rho (sectionSpace L S) ≤ rho L := by
  obtain ⟨m, hm, hd', hh⟩ := hA.spectrum_cut_multiple hB hC e hd
  have hmem := hh _ (rho_mem_spectrum _) _ (rho_mem_spectrum _)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_dvd hm hd'))).trans
    (le_csSup (spectrum_finite L).bddAbove hmem)

theorem spectrum_cut (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
    [Fintype S] [Fintype ↥(Sᶜ : Set ι)] :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ spectrum (project L Sᶜ),
      ∀ y ∈ spectrum (sectionSpace L S), m * x * y ∈ spectrum L := by
  obtain ⟨A, hA⟩ := exists_presentation L
  obtain ⟨B, hB⟩ := exists_presentation (project L Sᶜ)
  obtain ⟨C, hC⟩ := exists_presentation (sectionSpace L S)
  obtain ⟨m, hm, _, hh⟩ :=
    hA.spectrum_cut_multiple hB hC (hA.cutEquiv hB hC) (fun _ _ ↦ one_dvd _)
  exact ⟨m, hm, hh⟩

theorem rho_project_mul_section_le (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
    [Fintype S] [Fintype ↥(Sᶜ : Set ι)] :
    rho (project L Sᶜ) * rho (sectionSpace L S) ≤ rho L := by
  obtain ⟨m, hm, hh⟩ := spectrum_cut L S
  have hmem := hh _ (rho_mem_spectrum _) _ (rho_mem_spectrum _)
  rw [mul_assoc] at hmem
  exact (Nat.le_mul_of_pos_left _ hm).trans (le_csSup (spectrum_finite L).bddAbove hmem)

theorem rho_section_le (L : Submodule ℚ (ι → ℚ)) (S : Set ι) [Fintype S] :
    rho (sectionSpace L S) ≤ rho L := by
  classical
  exact (Nat.le_mul_of_pos_left _ (rho_pos _)).trans (rho_project_mul_section_le L S)

theorem rho_project_le (L : Submodule ℚ (ι → ℚ)) (S : Set ι) [Fintype S] :
    rho (project L S) ≤ rho L := by
  rw [← rho_dual (project L S), dual_project]
  exact (rho_section_le (dual L) S).trans_eq (rho_dual L)

theorem AtMost.project (h : AtMost L D) (S : Set ι) [Fintype S] :
    AtMost (Binary.project L S) D :=
  rho_le_iff.mp ((rho_project_le L S).trans (rho_le_iff.mpr h))

theorem AtMost.sectionSpace (h : AtMost L D) (S : Set ι) [Fintype S] :
    AtMost (Binary.sectionSpace L S) D :=
  rho_le_iff.mp ((rho_section_le L S).trans (rho_le_iff.mpr h))

end GroupOptimization.GeneralDeltaIP.Cap
