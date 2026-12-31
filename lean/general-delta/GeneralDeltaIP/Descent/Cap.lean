import GeneralDeltaChallenges.Descent
import GeneralDeltaIP.Saturation.Descent

/-! # Projected and supported caps on the two shores -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Cap Saturation

variable {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
  [Fintype S] [Fintype ↥(Sᶜ : Set ι)]

/-- Duality exchanges projection and section on the *same* labels. -/
theorem Cap.rho_project_mul_section_compl_le :
    rho (project L S) * rho (sectionSpace L Sᶜ) ≤ rho L := by
  have h := rho_project_mul_section_le (dual L) S
  rwa [← dual_sectionSpace, ← dual_project, rho_dual, rho_dual, rho_dual, mul_comm] at h

private theorem factor_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a * b ≤ a) : b = 1 :=
  le_antisymm (Nat.le_of_mul_le_mul_left (by simpa using h) ha) hb

/-- When a factor attains the cap, the opposite factor is one. -/
theorem Cap.rho_project_compl_eq_one_of_section_eq
    (h : rho (sectionSpace L S) = rho L) : rho (project L Sᶜ) = 1 := by
  apply factor_one (rho_pos L) (rho_pos _)
  simpa only [h, mul_comm] using rho_project_mul_section_le L S

theorem Cap.rho_section_compl_eq_one_of_project_eq
    (h : rho (project L S) = rho L) : rho (sectionSpace L Sᶜ) = 1 := by
  apply factor_one (rho_pos L) (rho_pos _)
  simpa only [h] using rho_project_mul_section_compl_le L S

/-- If neither pair descends, the maximizing projection and section must
lie on the same shore. -/
theorem Cap.descent_alternative (hd : 1 < rho L) :
    (rho (project L S) < rho L ∧ rho (project L Sᶜ) < rho L) ∨
    (rho (sectionSpace L S) < rho L ∧ rho (sectionSpace L Sᶜ) < rho L) ∨
    (rho (project L S) = rho L ∧ rho (sectionSpace L S) = rho L ∧
      rho (project L Sᶜ) = 1 ∧ rho (sectionSpace L Sᶜ) = 1) ∨
    (rho (project L Sᶜ) = rho L ∧ rho (sectionSpace L Sᶜ) = rho L ∧
      rho (project L S) = 1 ∧ rho (sectionSpace L S) = 1) := by
  rcases (rho_project_le L S).eq_or_lt with hp | hp
  · have ht := rho_section_compl_eq_one_of_project_eq L S hp
    rcases (rho_section_le L S).eq_or_lt with hs | hs
    · exact .inr (.inr (.inl ⟨hp, hs, rho_project_compl_eq_one_of_section_eq L S hs, ht⟩))
    · exact .inr (.inl ⟨hs, ht.trans_lt hd⟩)
  rcases (rho_project_le L Sᶜ).eq_or_lt with hq | hq
  · have hs : rho (sectionSpace L S) = 1 := by
      apply factor_one (rho_pos L) (rho_pos _)
      simpa only [hq] using rho_project_mul_section_le L S
    rcases (rho_section_le L Sᶜ).eq_or_lt with ht | ht
    · have hp' : rho (project L S) = 1 := by
        apply factor_one (rho_pos L) (rho_pos _)
        simpa only [ht, mul_comm] using rho_project_mul_section_compl_le L S
      exact .inr (.inr (.inr ⟨hq, ht, hp', hs⟩))
    · exact .inr (.inl ⟨hs.trans_lt hd, ht⟩)
  · exact .inl ⟨hp, hq⟩

/-- The common spectral multiplier is one at equality. A rank loss would
force the product to be at most half the cap. -/
theorem tightCut : TightCut := by
  intro ι _ L S _ _ h
  have he : project (modTwo L) Sᶜ = modTwo (project L Sᶜ) := by
    apply (project_modTwo_eq_iff L Sᶜ).mpr
    rcases (finrank_project_modTwo_le L Sᶜ).eq_or_lt with he | hl
    · exact he
    · have hb := twice_rho_project_mul_section_le_of_rank_loss L S hl
      rw [mul_assoc, h] at hb
      have := rho_pos L
      omega
  refine ⟨he, (modTwo_sectionSpace_eq_iff L S).mpr he, ?_⟩
  obtain ⟨m, hm, hm'⟩ := spectrum_cut L S
  have hb := le_csSup (spectrum_finite L).bddAbove
    (hm' _ (rho_mem_spectrum _) _ (rho_mem_spectrum _))
  rw [mul_assoc, h, mul_comm] at hb
  have hm1 := factor_one (rho_pos L) hm hb
  simpa only [hm1, one_mul] using hm'

/-- A section retaining the full cap inherits its entire spectrum from the
original space, and its binary reduction is the actual binary section. -/
theorem sectionSpace_of_rho_eq (h : rho (sectionSpace L S) = rho L) :
    modTwo (sectionSpace L S) = sectionSpace (modTwo L) S ∧
      spectrum (sectionSpace L S) ⊆ spectrum L := by
  have hq := rho_project_compl_eq_one_of_section_eq L S h
  obtain ⟨_, he, hm⟩ := tightCut L S (by rw [hq, one_mul, h])
  refine ⟨he, fun y hy ↦ ?_⟩
  simpa only [hq, one_mul] using hm _ (rho_mem_spectrum _) y hy

/-- The corresponding assertion for projections follows by duality. -/
theorem project_of_rho_eq (h : rho (project L S) = rho L) :
    project (modTwo L) S = modTwo (project L S) ∧
      spectrum (project L S) ⊆ spectrum L := by
  have hs := sectionSpace_of_rho_eq (dual L) S (by rw [← dual_project, rho_dual, rho_dual, h])
  rw [← dual_project, modTwo_dual, modTwo_dual, ← dual_project, spectrum_dual,
    spectrum_dual] at hs
  exact ⟨by simpa using congrArg dual hs.1.symm, hs.2⟩

end GroupOptimization.GeneralDeltaIP
