import GeneralDeltaChallenges.AstraLevels
import GeneralDeltaIP.Paper7.Selection
import GeneralDeltaIP.Spectral.Basic
import GeneralDeltaIP.Cap.Duality

/-! # Claim 18.A. Concentrate the lift in the row-space case. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Levels

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Systems Paper.S7 Terrain Gain
open Terminals (Frame)
open Shore

variable {n k m r q D L h B P : ℕ} {F : Terminals.Frame n} {T : Mat ℤ k n}
    {W : Mat ℤ r n} {π : Fin m → Fin n} {σ τ : Fin m → ℤ}

variable {δ ε : ℝ}

theorem rows (d : 0 < D) (hr : 0 < r) (hF : Coupled F) (ind : Independent F)
    (pack : F.packing q) (row : Cap.rowSpace T = dual F.space)
    (sign : ∀ i, |τ i| = 1) (flip : ∀ i, |σ i| = 1)
    (J : Finset (Fin m))
    (one : copied T π τ *ᵥ (fun i ↦ if i ∈ J then 1 else 0) = 0)
    (lim : PackLimit (copied T π τ) J r) (V : Mat ℤ r m)
    (cap : MaxMinors (fromRows (signedCols (copied T π τ) σ) V) D)
    (x : Fin m → ℝ) (p : Fin r → ℤ) (dh : 0 ≤ δ)
    (small : δ ≤ 1 / (sectionFactor r D r q : ℝ))
    (fac : (sectionFactor r D r q : ℝ) * δ ≤ ε) (onJ : On J x)
    (lev : Leveled (signedCols (copied T π τ) σ) V p δ x) :
    ∃ H ⊆ J, ∃ y, On H y ∧ Leveled (signedCols (copied T π τ) σ) V p ε y ∧
      Fits TUFamily (restrictCols H (signedCols (copied T π τ) σ)) := by
  have c : Coherent F q := ⟨hF.partition,hF.privateRows,hF.tu,ind,hF.exports,pack⟩
  obtain ⟨y,sub,⟨load,ker,gain⟩,tu⟩ := sectionSelection r D r q d hr F c T row π τ sign
    J one lim σ flip _ V id ⟨injective_id,fun _ h ↦ h,fun _ _ _ h _ ↦ h⟩ cap δ x p dh small onJ lev
  let H := positions id (univ.filter fun j ↦ y j ≠ 0)
  refine ⟨H,?_,y,?_,⟨fun i ↦ ⟨(load i).1,(load i).2.trans fac⟩,ker,gain⟩,?_⟩
  · intro j hj
    by_contra no
    exact (mem_filter.mp (mem_filter.mp hj).2).2 (sub j (onJ j no))
  · intro j hj
    by_contra ne
    exact hj (by simp [H,positions,ne])
  have b := rho_eq_one_iff_hasTUBasis.mpr tu
  rw [Cap.rho_dual] at b
  exact b.le

end GroupOptimization.GeneralDeltaIP.Astra.Levels
