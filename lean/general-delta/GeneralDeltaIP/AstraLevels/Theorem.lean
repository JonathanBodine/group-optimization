import GeneralDeltaIP.AstraLevels.Test
import GeneralDeltaIP.AstraLevels.Direction
import GeneralDeltaIP.Paper7.Rounding

/-! # Claim 18.A. Uniform conformal splitting in either polarity. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Levels

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Systems Paper.S7 Terrain Gain
open Terminals (Frame)
open Shore

variable {n k m r q D L h B P : ℕ} {F : Terminals.Frame n} {T : Mat ℤ k n}
    {W : Mat ℤ r n} {π : Fin m → Fin n} {σ τ : Fin m → ℤ}

theorem perRank (D r q : ℕ) (d : 1 ≤ D) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ {n k : ℕ} (F : Frame n) (pol : Bool)
      (T : Mat ℤ k n) (W : Mat ℤ r n),
      Coupled F → Independent F → F.packing q →
      Cap.rowSpace T = dual (polar pol F.space) →
      MaxMinors (fromRows T W) D → Gain.Splits T W b := by
  by_cases hr : r = 0
  · subst r
    exact ⟨1,le_rfl,fun _ _ T W _ _ _ _ _ ↦ vacuous T W⟩
  have pos : 0 < r := Nat.pos_of_ne_zero hr
  obtain ⟨ε,L,e,e1,l,solve⟩ := sectionRounding r D pos d
  obtain ⟨P,pin⟩ := Pins.fewPins.2 r q pos
  let f := (sectionFactor r D r q : ℝ)
  have fp : 0 < f := by unfold f sectionFactor sectionHeight; positivity
  let a := 1 + (P : ℝ) + f
  have ap : 0 < a := by unfold a; positivity
  let δ := ε / a
  have dp : 0 < δ := div_pos e ap
  have ma : a * δ = ε := mul_div_cancel₀ ε ap.ne'
  have le : δ ≤ ε := by
    calc
      _ = 1 * δ := (one_mul _).symm
      _ ≤ a * δ := mul_le_mul_of_nonneg_right (by unfold a; linarith) dp.le
      _ = ε := ma
  have fac : f * δ ≤ ε :=
    (mul_le_mul_of_nonneg_right (show f ≤ a by unfold a; linarith) dp.le).trans ma.le
  have mass : (P : ℝ) * δ ≤ ε :=
    (mul_le_mul_of_nonneg_right (show (P : ℝ) ≤ a by unfold a; linarith) dp.le).trans ma.le
  have small : δ ≤ 1 / f := (le_div_iff₀ fp).mpr ((mul_comm δ f).le.trans (fac.trans e1))
  obtain ⟨b,hb,split⟩ := copySplitting r D δ L pos d dp (le.trans e1) l
  refine ⟨b,hb,?_⟩
  intro n k F pol T W hF ind pack row cap
  exact split T W cap (test d pos hF ind pack pol row cap pin solve dp.le le small fac mass)

theorem conformal : Conformal := by
  intro D h q d
  choose b hb solve using fun r ↦ perRank D r q d
  let B := (range (h+1)).sup b
  have le {r : ℕ} (hr : r ≤ h) : b r ≤ B := le_sup (f := b) (mem_range.mpr (Nat.lt_succ_of_le hr))
  refine ⟨B,(hb h).trans (le le_rfl),?_⟩
  intro n k r F p T W hF ind pack row hr cap
  exact useBound (le hr) (solve r F p T W hF ind pack row cap)

end GroupOptimization.GeneralDeltaIP.Astra.Levels
