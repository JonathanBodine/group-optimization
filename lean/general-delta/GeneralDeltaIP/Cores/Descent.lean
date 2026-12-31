import GeneralDeltaIP.Cores.Parts
import GeneralDeltaIP.Spectral.Basic
import GeneralDeltaIP.Test.Basic

/-! # Spectral induction and failure of the depth requirement -/

namespace GroupOptimization.GeneralDeltaIP.Core

open Binary Cap Saturation

variable {ι κ : Type} [Fintype ι] [Fintype κ] {L : Submodule ℚ (ι → ℚ)}
    {M : Submodule ℚ (κ → ℚ)} {A a w D : ℕ}

theorem spectrumCard_minor_le (h : Minor L M) : spectrumCard M ≤ spectrumCard L := by
  rename_i e f
  revert f
  induction h with
  | refl =>
    intro f
    obtain rfl := Subsingleton.elim f e
    exact le_rfl
  | @project κ M hm S ih =>
    intro f
    have := hm.finite
    let := Fintype.ofFinite κ
    exact (spectrumCard_project_le M S).trans ih
  | @sectionSpace κ M hm S ih =>
    intro f
    have := hm.finite
    let := Fintype.ofFinite κ
    exact (spectrumCard_section_le M S).trans ih

theorem Smaller.minor (h : Smaller L A) (hm : Minor L M) : Smaller M A :=
  fun N hn ht ↦ h N (hm.trans hn) (lt_of_lt_of_le ht (spectrumCard_minor_le hm))

theorem one_lt_rho_of_pos (h : 0 < d₂ L) : 1 < rho L := by
  by_contra! he
  exact (Nat.ne_of_gt h) (d₂_eq_zero_of_cap_one (rho_le_iff.mp he))

/-- Above the displayed budget, a low cut cannot split into two smaller
spectra. On the full side both children pass a test one level shorter. -/
theorem high_distance (hD : rho L ≤ D) (hs : Smaller L A) {n : ℕ}
    (h : 2 * A + n * (w + 2 * Nat.log 2 D) < d₂ L) : Requirement w n L := by
  induction n generalizing ι with
  | zero => exact Requirement.zero
  | succ n ih =>
    have hr := one_lt_rho_of_pos (lt_of_le_of_lt (Nat.zero_le _) h)
    rw [Nat.succ_mul n] at h
    apply Requirement.succ_iff.mpr
    intro S _ _ low
    have ho := low.order_le hD
    have hp := d₂_le_project_add_cutOrder L S
    have ht := d₂_le_sectionSpace_add_cutOrder L S
    have pX : Minor L (project L S) := .project .refl _
    have pY : Minor L (project L Sᶜ) := .project .refl _
    have tX : Minor L (sectionSpace L S) := .sectionSpace .refl _
    have tY : Minor L (sectionSpace L Sᶜ) := .sectionSpace .refl _
    rcases spectralCut L S hr with ⟨x,y⟩ | ⟨x,y⟩ | ⟨eq,full⟩
    · have := hs _ pX x
      have := hs _ pY y
      omega
    · have := hs _ tX x
      have := hs _ tY y
      omega
    refine ⟨eq, ?_⟩
    rcases full with ⟨ep,et,p,t,_⟩ | ⟨ep,et,p,t,_⟩
    · have hp₀ := d₂_eq_zero_of_cap_one (rho_le_iff.mp p.le)
      have ht₀ := d₂_eq_zero_of_cap_one (rho_le_iff.mp t.le)
      exact .inl ⟨p, t, ep, et,
        ih (pX.rho_le.trans hD) (hs.minor pX) (by omega),
        ih (tX.rho_le.trans hD) (hs.minor tX) (by omega)⟩
    have hp₀ := d₂_eq_zero_of_cap_one (rho_le_iff.mp p.le)
    have ht₀ := d₂_eq_zero_of_cap_one (rho_le_iff.mp t.le)
    exact .inr ⟨p, t, ep, et,
      ih (pY.rho_le.trans hD) (hs.minor pY) (by omega),
      ih (tY.rho_le.trans hD) (hs.minor tY) (by omega)⟩

theorem failure : Failure :=
  fun _ _ _ _ _ hD hs no ↦ le_of_not_gt fun h ↦ no (high_distance hD hs h)

theorem estimate : Estimate := by
  intro ι _ L D A w a hw hD hs test κ _ M hm hi
  by_contra! far
  have hb := lt_of_le_of_lt (le_max_right _ _) far
  have hq := high_distance (hm.rho_le.trans hD) (hs.minor hm) hb
  obtain _ | w := w
  · omega
  have hc := hq.internalFour_modTwo hw hi
  have hr := one_lt_rho_of_pos (lt_of_le_of_lt (Nat.zero_le _) hb)
  exact (not_lt_of_ge (test M hm hr hi hc hq)) (lt_of_le_of_lt (le_max_left _ _) far)

end GroupOptimization.GeneralDeltaIP.Core
