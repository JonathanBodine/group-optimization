import GeneralDeltaIP.Spectral.Card
import GeneralDeltaIP.Descent.Cap
import GeneralDeltaIP.Saturation.Regular
import GeneralDeltaIP.Binary.CutOrder
import GeneralDeltaIP.Regularity.Lift

/-! # Spectral descent across a cut

Cardinality equality makes the projection–section cap bound tight.
Consequently the reduction on the surviving factor commutes with the
operation. When both factors on one shore survive, the difference of their
ranks computes the same cut order over both fields.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Cap Saturation Module

variable {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)}

theorem hasTUBasis_of_rho_eq_one (h : rho L = 1) : HasTUBasis L := by
  obtain ⟨r, B, _, hb, ht, _⟩ := exists_tu_presentation_of_atMost_one (rho_le_iff.mp h.le)
  exact ⟨r, B, hb, ht⟩

/-- The cap-one and TU formulations of the opposite-shore requirement agree. -/
theorem rho_eq_one_iff_hasTUBasis : rho L = 1 ↔ HasTUBasis L := by
  refine ⟨hasTUBasis_of_rho_eq_one, ?_⟩
  rintro ⟨_, B, hp, ht⟩
  rw [← hp.2]
  exact le_antisymm (rho_le_iff.mpr (Binary.tu_lift ht).1) (rho_pos _)

variable (L) (S : Set ι) [Fintype S] [Fintype ↥(Sᶜ : Set ι)]

/-- Full cardinality of a projection certifies exact reduction on that
shore and cap one for the section on the opposite shore. -/
theorem project_of_spectrumCard_eq (h : spectrumCard (project L S) = spectrumCard L) :
    spectrum (project L S) = spectrum L ∧ rho (sectionSpace L Sᶜ) = 1 ∧
      project (modTwo L) S = modTwo (project L S) ∧
      finrank (ZMod 2) (project (modTwo L) S) = finrank ℚ (project L S) := by
  have he := spectrum_eq_of_project_card_eq L S h
  have hr : rho (project L S) = rho L := congrArg sSup he
  have hp := (project_of_rho_eq L S hr).1
  exact ⟨he, rho_section_compl_eq_one_of_project_eq L S hr, hp,
    (project_modTwo_eq_iff L S).mp hp⟩

/-- The corresponding assertion for sections. -/
theorem sectionSpace_of_spectrumCard_eq
    (h : spectrumCard (sectionSpace L S) = spectrumCard L) :
    spectrum (sectionSpace L S) = spectrum L ∧ rho (project L Sᶜ) = 1 ∧
      modTwo (sectionSpace L S) = sectionSpace (modTwo L) S ∧
      finrank (ZMod 2) (sectionSpace (modTwo L) S) = finrank ℚ (sectionSpace L S) := by
  have he := spectrum_eq_of_section_card_eq L S h
  have hr : rho (sectionSpace L S) = rho L := congrArg sSup he
  have hs := (sectionSpace_of_rho_eq L S hr).1
  exact ⟨he, rho_project_compl_eq_one_of_section_eq L S hr, hs,
    by rw [← hs, finrank_modTwo]⟩

/-- Orient the cut toward a projection of full cardinality. The opposite
section must descend, so it remains to examine just the section here. -/
private theorem oriented (X Y : Set ι) [Fintype X] [Fintype Y] (hY : Y = Xᶜ)
    (hd : 1 < rho L) (hp : spectrumCard (project L X) = spectrumCard L) :
    (spectrumCard (sectionSpace L X) < spectrumCard L ∧
      spectrumCard (sectionSpace L Y) < spectrumCard L) ∨
    (cutOrder L X = cutOrder (modTwo L) X ∧ FullSpectrumSide L X Y) := by
  subst Y
  obtain ⟨ep, ht, _, rp⟩ := project_of_spectrumCard_eq L X hp
  rcases (spectrumCard_section_le L X).eq_or_lt with hs | hs
  · obtain ⟨es, hq, _, rs⟩ := sectionSpace_of_spectrumCard_eq L X hs
    refine .inr ⟨?_, ep, es, hq, ht, hasTUBasis_of_rho_eq_one hq, hasTUBasis_of_rho_eq_one ht⟩
    have hb := cutOrder_add_finrank_sectionSpace (modTwo L) X
    rw [rs, rp] at hb
    exact Nat.add_right_cancel ((cutOrder_add_finrank_sectionSpace L X).trans hb.symm)
  · exact .inl ⟨hs, spectrumCard_section_lt_of_rho_lt L Xᶜ (ht.trans_lt hd)⟩

theorem spectralCut : SpectralCut := by
  intro ι _ L S _ _ hd
  rcases (spectrumCard_project_le L S).eq_or_lt with hp | hp
  · rcases oriented L S Sᶜ rfl hd hp with hs | ⟨he, hf⟩
    · exact .inr (.inl hs)
    · exact .inr (.inr ⟨he, .inl hf⟩)
  rcases (spectrumCard_project_le L Sᶜ).eq_or_lt with hq | hq
  · rcases oriented L Sᶜ S (compl_compl S).symm hd hq with hs | ⟨he, hf⟩
    · exact .inr (.inl hs.symm)
    · rw [cutOrder_compl, cutOrder_compl] at he
      exact .inr (.inr ⟨he, .inr hf⟩)
  · exact .inl ⟨hp, hq⟩

end GroupOptimization.GeneralDeltaIP
