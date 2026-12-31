import GeneralDeltaIP.Cap.Descent
import GeneralDeltaIP.Saturation.Cut

/-!
# Cap descent with a factor for each lost binary rank

The multiplier for the product of the spectra in fact e001c5d5dcba9a11 is
divisible by the full power of two forced by the projected rank loss.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.GeneralDeltaIP.Saturation

open Binary Cap

variable {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
  [Fintype S] [Fintype ↥(Sᶜ : Set ι)]

theorem spectrum_cut_with_rank_loss :
    ∃ m : ℕ, 0 < m ∧
      2 ^ (finrank ℚ (project L Sᶜ) - finrank (ZMod 2) (project (modTwo L) Sᶜ)) ∣ m ∧
      ∀ x ∈ spectrum (project L Sᶜ), ∀ y ∈ spectrum (sectionSpace L S), m * x * y ∈ spectrum L := by
  obtain ⟨A, hA⟩ := exists_presentation L
  obtain ⟨B, hB⟩ := exists_presentation (project L Sᶜ)
  obtain ⟨C, hC⟩ := exists_presentation (sectionSpace L S)
  apply hA.spectrum_cut_multiple hB hC (hA.cutEquiv hB hC)
  exact fun I J => pow_two_dvd_cut_normalized hA _ I J rfl

theorem rank_loss_pow_mul_rho_project_mul_section_le :
    2 ^ (finrank ℚ (project L Sᶜ) - finrank (ZMod 2) (project (modTwo L) Sᶜ)) *
      rho (project L Sᶜ) * rho (sectionSpace L S) ≤ rho L := by
  obtain ⟨m, hm, hd, h⟩ := spectrum_cut_with_rank_loss L S
  have hmem := h _ (rho_mem_spectrum _) _ (rho_mem_spectrum _)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_dvd hm hd))).trans
    (le_csSup (spectrum_finite L).bddAbove hmem)

theorem twice_rho_project_mul_section_le_of_rank_loss
    (h : finrank (ZMod 2) (project (modTwo L) Sᶜ) < finrank ℚ (project L Sᶜ)) :
    2 * rho (project L Sᶜ) * rho (sectionSpace L S) ≤ rho L := by
  have hd := Nat.sub_pos_of_lt h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  rw [pow_one] at hp
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)).trans
    (rank_loss_pow_mul_rho_project_mul_section_le L S)

end GroupOptimization.GeneralDeltaIP.Saturation
