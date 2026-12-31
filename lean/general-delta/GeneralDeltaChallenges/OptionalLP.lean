import GeneralDeltaChallenges.FiniteLP
import GeneralDeltaChallenges.FiberCode

/-! # Optimizing when the polyhedron may be empty -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FiniteLP

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I J : Type} [Fintype J]

def Problem.holds (P : Problem I J) (x : J → ℚ) :=
  P.A.map (Int.castRingHom ℚ) *ᵥ x ≤ (fun i ↦ (P.b i : ℚ))

def Problem.maximizes (P : Problem I J) (x : J → ℚ) :=
  P.holds x ∧ ∀ y, P.holds y → (fun j ↦ (P.c j : ℚ)) ⬝ᵥ y ≤ (fun j ↦ (P.c j : ℚ)) ⬝ᵥ x

def Problem.noRay (P : Problem I J) :=
  ∀ z : J → ℚ, P.A.map (Int.castRingHom ℚ) *ᵥ z ≤ 0 → (fun j ↦ (P.c j : ℚ)) ⬝ᵥ z ≤ 0

/-- A point is required only if feasible. A single positive denominator covers every coordinate. -/
def Optional : Prop :=
  ∀ B : ℕ, ∃ (code : ICode) (d e : ℕ),
    ∀ {m n : ℕ} (P : Problem (Fin m) (Fin n)), P.Small B → P.noRay →
      Runs code d e (Gain.cost P.input) P.input fun out ↦
        ∃ (p : ℕ) (x : Fin n → ℤ), 0 < p ∧
          ((∃ y, P.holds y) → P.maximizes (fun j ↦ (x j : ℚ) / (p : ℚ))) ∧
          out = .pair (.rat p) (.integerVector x)

end GroupOptimization.GeneralDeltaIP.FiniteLP
