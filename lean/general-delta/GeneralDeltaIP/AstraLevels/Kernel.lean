import GeneralDeltaIP.AstraLevels.Copies
import GeneralDeltaIP.AstraLevels.Restrict
import GeneralDeltaIP.AstraPins.Theorem
import GeneralDeltaIP.WireOrientation.Sign
import GeneralDeltaIP.NestedFits.Results
import GeneralDeltaIP.Spectral.Basic

/-! # Claim 18.A. A bounded set of exceptional copies in the kernel case. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Levels

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Systems Paper.S7 Terrain Gain
open Terminals (Frame)
open Shore

variable {n k m r q D L h B P : ℕ} {F : Terminals.Frame n} {T : Mat ℤ k n}
    {W : Mat ℤ r n} {π : Fin m → Fin n} {σ τ : Fin m → ℤ}

open Gain.Wiring.Orientation
open private regular from GeneralDeltaIP.WireOrientation.Sign

def PinBound (r q P : ℕ) :=
  ∀ {n k : ℕ} (F : Frame n) (T : Mat ℤ k n), Coupled F → Cap.rowSpace T = F.space →
    F.packing q → Pins.Limit r P T

theorem pinsOnCopies (bound : PinBound r q P) (hF : Coupled F) (pack : F.packing q)
    (row : Cap.rowSpace T = F.space) (sign : ∀ i, |τ i| = 1) (flip : ∀ i, |σ i| = 1)
    (J : Finset (Fin m)) (ne : J.Nonempty)
    (one : copied T π τ *ᵥ (fun i ↦ if i ∈ J then 1 else 0) = 0)
    (lim : PackLimit (copied T π τ) J r) :
    ∃ K ⊆ J, K.card ≤ P ∧
      Fits TUFamily (restrictCols (J \ K) (signedCols (copied T π τ) σ)) := by
  have : Nonempty (Fin J.card) := ⟨⟨0,card_pos.mpr ne⟩⟩
  let e := J.orderEmbOfFin rfl
  let U := copied T π τ
  obtain ⟨G,g,p,grow⟩ := onCopies hF pack row (π ∘ e) (τ := τ ∘ e) (fun i ↦ sign _)
  obtain ⟨a,b⟩ := localLimit J one lim
  obtain ⟨Z,z,keep⟩ := bound G (restrictCols J U) g grow p a b
  let K := Z.image e
  refine ⟨K,image_subset_iff.mpr (fun i _ ↦ J.orderEmbOfFin_mem rfl i),card_image_le.trans z,?_⟩
  have tu := keep (univ \ Z) (Subset.refl _) 1 (by simp)
  have tn : Fits TUFamily (restrictCols (univ \ Z) (restrictCols J U)) := by
    have eq : signedCols (restrictCols (univ \ Z) (restrictCols J U)) 1 =
        restrictCols (univ \ Z) (restrictCols J U) := by ext; simp [signedCols]
    rw [eq] at tu
    exact (rho_eq_one_iff_hasTUBasis.mpr tu).le
  have fit : Fits TUFamily (restrictCols (J \ K) U) := (fits_sdiff J Z).mp tn
  exact regular fit (s := σ ∘ (J \ K).orderEmbOfFin rfl) (fun i ↦ flip _)

end GroupOptimization.GeneralDeltaIP.Astra.Levels
