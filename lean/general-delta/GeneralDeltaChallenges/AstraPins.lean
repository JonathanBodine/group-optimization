import GeneralDeltaChallenges.AstraSystems
import GeneralDeltaChallenges.Paper7Rounding
import GeneralDeltaChallenges.Spectral
import GeneralDeltaChallenges.Paper6Spectrum

/-! # Lemma 18.3. Zero pins, further restrictions and signs. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pins

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Systems Paper.S6
open Terminals (Frame)
open Paper.S6.Signed Gain.Reading Stable.Clause

variable {t m n c r p D q : ℕ} {A : Mat ℤ m t} {F : Frame n}
    {T : Mat ℤ r n} {C : Fin c → Finset (Fin t)}

/-- The signed submatrix is formed *after* further zero pins.
A TU basis of the restricted equation space defines the resulting
kernel even when the original rows are redundant. -/
def Persistent (T : Mat ℤ r n) (Z : Finset (Fin n)) :=
  ∀ H ⊆ univ \ Z, ∀ σ : Fin H.card → ℤ, (∀ j, |σ j| = 1) →
    HasTUBasis (Cap.rowSpace (Gain.signedCols (Gain.restrictCols H T) σ))

def Limit (c P : ℕ) (T : Mat ℤ r n) :=
  T *ᵥ (1 : Fin n → ℤ) = 0 → Gain.PackLimit T univ c →
    ∃ Z : Finset (Fin n), Z.card ≤ P ∧ Persistent T Z

def FewPins : Prop :=
  (∀ c D : ℕ, 1 ≤ c → 1 ≤ D → ∃ P : ℕ, ∀ {n r : ℕ} (F : Frame n) (T : Mat ℤ r n),
    Coupled F → Cap.rowSpace T = F.space → Cap.rho (dual F.space) ≤ D → Limit c P T) ∧
  (∀ c q : ℕ, 1 ≤ c → ∃ P : ℕ, ∀ {n r : ℕ} (F : Frame n) (T : Mat ℤ r n),
    Coupled F → Cap.rowSpace T = F.space → F.packing q → Limit c P T)

end GroupOptimization.GeneralDeltaIP.Astra.Pins
