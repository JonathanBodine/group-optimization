import GeneralDeltaIP.Cores.Descent

/-!
# The tested-minor reduction and restoration

For fixed parameters a single bound works on all spectra of a given
cardinality. No enumeration of the subsets of the spectrum is needed.
-/

namespace GroupOptimization.GeneralDeltaIP.Core

open Binary Cap Saturation

variable {ι κ : Type} [Fintype ι] [Fintype κ] {L : Submodule ℚ (ι → ℚ)}
    {M : Submodule ℚ (κ → ℚ)} {A a w D : ℕ}

theorem Restoration.atCard (restore : Restoration) (hD : 1 ≤ D) (hw : 3 ≤ w) (a k : ℕ) :
    ∃ b : ℕ, ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
      rho L ≤ D → spectrumCard L ≤ k → Tested w a L → d₂ L ≤ b := by
  induction k with
  | zero =>
    exact ⟨0, fun L _ h _ ↦ False.elim (Nat.not_le_of_gt (spectrumCard_pos L) h)⟩
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨b,hb⟩ := restore D hD (max a (2 * A + w * (w + 2 * Nat.log 2 D)))
    refine ⟨b, ?_⟩
    intro ι _ L hL hcard test
    have hs : Smaller L A := by
      intro κ _ M hm hM
      exact hA M (hm.rho_le.trans hL) (by omega) (test.minor hm)
    exact hb L hL (estimate L D A w a hw hL hs test)

theorem Restoration.tested (restore : Restoration) : TestedBound := by
  intro D hD w hw a
  obtain ⟨b,hb⟩ := restore.atCard hD hw a D
  exact ⟨b,fun L hL test ↦ hb L hL (spectrumCard_le hL) test⟩

theorem TestedBound.restore (h : TestedBound) : Restoration := by
  intro D hD b
  obtain ⟨a,ha⟩ := h D hD 3 le_rfl b
  exact ⟨a,fun L hL hb ↦ ha L hL (fun M hm _ hi _ _ ↦ hb M hm hi)⟩

theorem equivalence : Equivalence := ⟨Restoration.tested, TestedBound.restore⟩

end GroupOptimization.GeneralDeltaIP.Core
