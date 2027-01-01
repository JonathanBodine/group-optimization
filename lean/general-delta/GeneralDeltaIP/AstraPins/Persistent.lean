import GeneralDeltaChallenges.AstraPins
import GeneralDeltaIP.WireRestriction.Core
import GeneralDeltaIP.WireOrientation.Sign
import GeneralDeltaIP.Spectral.Basic

/-! # Lemma 18.3. Regularity persists through any further pins and signs. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pins

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Systems Paper.S6
open Terminals (Frame)
open Paper.S6.Signed Gain.Reading Stable.Clause

variable {t m n c r p D q : ℕ} {A : Mat ℤ m t} {F : Frame n}
    {T : Mat ℤ r n} {C : Fin c → Finset (Fin t)}

open Gain
open private regular from GeneralDeltaIP.WireOrientation.Sign

theorem persist {Z : Finset (Fin n)} (fit : Fits TUFamily (restrictCols (univ \ Z) T)) :
    Persistent T Z := by
  intro H sub σ hs
  have reg := (fits_image (Wiring.keep (univ \ Z) H)).mp
    (ConeWidth.restrict_regular fit _)
  rw [Wiring.image_keep,Finset.inter_eq_right.mpr sub] at reg
  have b := regular reg hs
  exact hasTUBasis_of_rho_eq_one (le_antisymm b (Cap.rho_pos _))

end GroupOptimization.GeneralDeltaIP.Astra.Pins
