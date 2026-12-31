import GeneralDeltaChallenges.Descent
import Mathlib.Data.Set.Card

/-! # Descent by the number of distinct normalized minors

The cut alternative in the Reduction of 8714688ae8ac4533. A surviving
shore retains every spectral value under both operations. Its opposite
shore has totally unimodular row bases under both operations.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Cap Saturation

/-- Count distinct nonzero normalized magnitudes, ignoring multiplicity. -/
noncomputable def Cap.spectrumCard {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) : ℕ :=
  (spectrum L).ncard

/-- A totally unimodular integral row basis of the rational space exists. -/
def HasTUBasis {ι : Type} (L : Submodule ℚ (ι → ℚ)) : Prop :=
  ∃ (r : ℕ) (B : Matrix (Fin r) ι ℤ), Presents B L ∧ B.IsTotallyUnimodular

/-- The two shores are passed separately to allow either orientation of a cut. -/
def FullSpectrumSide {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ))
    (X Y : Set ι) [Fintype X] [Fintype Y] : Prop :=
  spectrum (project L X) = spectrum L ∧ spectrum (sectionSpace L X) = spectrum L ∧
    rho (project L Y) = 1 ∧ rho (sectionSpace L Y) = 1 ∧
    HasTUBasis (project L Y) ∧ HasTUBasis (sectionSpace L Y)

/-- At cap above one, both projections descend, both sections descend,
or the cut order survives reduction and one shore retains both spectra. -/
def SpectralCut : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
    [Fintype S] [Fintype ↥(Sᶜ : Set ι)], 1 < rho L →
    (spectrumCard (project L S) < spectrumCard L ∧
      spectrumCard (project L Sᶜ) < spectrumCard L) ∨
    (spectrumCard (sectionSpace L S) < spectrumCard L ∧
      spectrumCard (sectionSpace L Sᶜ) < spectrumCard L) ∨
    (cutOrder L S = cutOrder (modTwo L) S ∧
      (FullSpectrumSide L S Sᶜ ∨ FullSpectrumSide L Sᶜ S))

end GroupOptimization.GeneralDeltaIP
