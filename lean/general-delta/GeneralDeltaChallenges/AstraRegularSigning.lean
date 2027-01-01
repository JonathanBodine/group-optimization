import GeneralDeltaChallenges.AstraRegularBasic
import GeneralDeltaChallenges.Relations
import GroupOptimization.Statements.SignedSums

/-! # The signed-lift criterion, Appendix B -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations Module Polyhedra

/-- A ternary word reduces to the characteristic vector of its support. -/
def SignedLift {E : Type} [Fintype E] (V : Space E) (U : Submodule ℚ (E → ℚ)) :=
  finrank ℚ U = finrank (ZMod 2) V ∧
  ∀ x ∈ V, ∃ y : E → ℤ, (∀ i, Ternary (y i)) ∧ (fun i ↦ (y i : ℚ)) ∈ U ∧
    (fun i ↦ (y i : ZMod 2)) = x

/-- B.1. The final assertion also allows redundant rows. -/
def SignedCriterion : Prop :=
  ∀ {E : Type} [Fintype E] (V : Space E),
    (Regular V ↔ ∃ U, SignedLift V U) ∧
    ∀ {r : ℕ} (T : Matrix (Fin r) E ℤ), T.IsTotallyUnimodular → rowSpace T = V →
      SignedLift V (Cap.rowSpace T) ∧ ∀ X : Set E, ∀ [Fintype X],
        finrank ℚ (project (Cap.rowSpace T) X) = finrank (ZMod 2) (project V X)

end GroupOptimization.GeneralDeltaIP.Astra.Regular
