import GeneralDeltaChallenges.AstraSystems
import GeneralDeltaChallenges.Paper7Selection

/-! # Claim 18.A. Conformal splitting on a signed system in either polarity. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Levels

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Systems Paper.S7 Terrain Gain
open Terminals (Frame)
open Shore

variable {n k m r q D L h : ℕ} {F : Terminals.Frame n} {T : Mat ℤ k n}
    {W : Mat ℤ r n} {π : Fin m → Fin n} {σ τ : Fin m → ℤ}

/-- The same primitive direction as in the hypothesis occurs in each
piece. The number of copies and the multiplier are unbounded. -/
def Splitting (T : Mat ℤ k n) (W : Mat ℤ r n) (B : ℕ) :=
  ∀ (z : Fin n → ℤ) (ζ : Fin r → ℤ) (b : ℕ),
    T *ᵥ z = 0 → (∃ a, a ⬝ᵥ ζ = 1) → 1 ≤ b → W *ᵥ z = (b : ℤ) • ζ →
    ∃ (s : ℕ) (y : Fin s → Fin n → ℤ) (j : Fin s → ℕ),
      ∑ i, y i = z ∧ ∀ i, T *ᵥ y i = 0 ∧ W *ᵥ y i = (j i : ℤ) • ζ ∧
        (1 ≤ j i ∧ j i ≤ B) ∧
        ∀ l, (0 ≤ z l → 0 ≤ y i l) ∧ (z l ≤ 0 → y i l ≤ 0)

/-- T gives the equations for the chosen space R. The joint minor
bound is required only for the stack with the level rows W. -/
def Conformal : Prop :=
  ∀ D h q : ℕ, 1 ≤ D → ∃ B : ℕ, 1 ≤ B ∧
    ∀ {n k r : ℕ} (F : Terminals.Frame n) (p : Bool)
      (T : Mat ℤ k n) (W : Mat ℤ r n),
      Coupled F → Independent F → F.packing q →
      Cap.rowSpace T = dual (polar p F.space) →
      r ≤ h → MaxMinors (fromRows T W) D → Splitting T W B

end GroupOptimization.GeneralDeltaIP.Astra.Levels
