import GeneralDeltaChallenges.Cores
import GeneralDeltaIP.Components.Bound
import GeneralDeltaIP.Minors.Descent

/-! # Component tests at small caps -/

namespace GroupOptimization.GeneralDeltaIP.Core

open Binary Cap Saturation

theorem partTest : PartTest := by
  intro ι L w a
  constructor
  · intro h κ _ M hm hM hi hb hr
    obtain ⟨lo,hi⟩ := h M hm hM hi hb hr
    rcases le_or_gt (rho M) 3 with small | large
    · exact (componentTestThree M (rho_le_iff.mp small) a).mpr (lo small)
    exact hi large
  intro h κ _ M hm hM hi hb hr
  have hd := h M hm hM hi hb hr
  exact ⟨fun _ ↦ componentTest_of_le hd, fun _ ↦ hd⟩

/-- The count is bounded by D because the normalized spectrum lies in [1,D]. -/
theorem spectrumCard_le {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)}
    {D : ℕ} (h : rho L ≤ D) : spectrumCard L ≤ D := by
  have hs : spectrum L ⊆ Set.Icc 1 D := fun d hd ↦
    ⟨pos_of_mem_spectrum hd, atMost_iff_spectrum.mp (rho_le_iff.mp h) d hd⟩
  simpa [spectrumCard, Nat.card_Icc] using Set.ncard_le_ncard hs

end GroupOptimization.GeneralDeltaIP.Core
