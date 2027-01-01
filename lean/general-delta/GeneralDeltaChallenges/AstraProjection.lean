import GeneralDeltaChallenges.Paper2Common

/-! # Lemma 2.5. Projection indices and reduction modulo a prime -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Module Saturation Cap Paper.S2

variable {E : Type}

/-- Restriction on the integral ambient lattices. -/
def forget (X : Set E) : (E → ℤ) →ₗ[ℤ] (X → ℤ) where
  toFun u i := u i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def projected (L : Submodule ℚ (E → ℚ)) (X : Set E) :=
  ((integralPoints L).map (forget X)).comap (integralPoints (project L X)).subtype

def projectionIndex (L : Submodule ℚ (E → ℚ)) (X : Set E) :=
  Nat.card (integralPoints (project L X) ⧸ projected L X)

/-- The program accepts an arbitrary integral row basis, without requiring a
lattice basis. The projection and section bounds apply at each minor step. -/
def ProjectionAndReduction : Prop :=
  PrimeChart.Program ∧
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ))
      (X : Set E) [Fintype X] [Fintype ↥(Xᶜ : Set E)],
    projectionIndex L X * rho (project L X) * rho (sectionSpace L Xᶜ) ≤ rho L ∧
    rho (project L X) ≤ rho L ∧ rho (sectionSpace L X) ≤ rho L ∧
    ∀ p : ℕ, ∀ [Fact p.Prime],
      let a := finrank ℚ (project L X)
      let b := finrank (ZMod p) (project (modP p L) X)
      finrank (ZMod p) (modP p L) = finrank ℚ L ∧
      b ≤ a ∧ p ^ (a - b) ∣ projectionIndex L X ∧ a - b ≤ Nat.log p (rho L) ∧
      project (modP p L) X ≤ modP p (project L X) ∧
      modP p (sectionSpace L Xᶜ) ≤ sectionSpace (modP p L) Xᶜ ∧
      b + (a - b) = finrank (ZMod p) (modP p (project L X)) ∧
      finrank (ZMod p) (modP p (sectionSpace L Xᶜ)) + (a - b) =
        finrank (ZMod p) (sectionSpace (modP p L) Xᶜ)

end GroupOptimization.GeneralDeltaIP.Astra
