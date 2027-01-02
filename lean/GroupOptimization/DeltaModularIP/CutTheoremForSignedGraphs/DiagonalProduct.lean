import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut

/-- Equation (I.2). Under the standing hypotheses of Case 2 in the proof of
Proposition I.14, take the character and subspaces of Lemma I.13. The two
diagonal form values have the same product for 1 and ψ. -/
theorem diagonalProduct [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (_hq : H.PackingAtMost q) (_hG : 2 ≤ Fintype.card G)
    (ρ : G) (_hρ : H.Missing ρ)
    (_rankA : 10 * c G + 10 < (H.diagonalBlock H.A).rank)
    (_rankB : 10 * c G + 10 < (H.diagonalBlock H.B).rank)
    (ψ : AddChar G ℂ) (_hψ : ψ ≠ 1)
    (YA : Submodule H.𝔽 (H.A → H.𝔽)) (YB : Submodule H.𝔽 (H.B → H.𝔽))
    (_hA : finrank H.𝔽 ((H.A → H.𝔽) ⧸ YA) < c G)
    (_hB : finrank H.𝔽 ((H.B → H.𝔽) ⧸ YB) < c G) (tests : H.FailedTests ψ YA YB) :
    let A := H.extend H.A
    let B := H.extend H.B
    ∀ a ∈ YA, ∀ a' ∈ YA, ∀ b ∈ YB, ∀ b' ∈ YB,
      H.form 1 (A a) (A a') * H.form 1 (B b) (B b') =
      H.form ψ (A a) (A a') * H.form ψ (B b) (B b') := by
  intro A B a ha a' ha' b hb b' hb'
  have eq := tests.2 a ha a' ha' b hb b' hb'
  have four (χ : AddChar G ℂ) :
      H.quadruple χ (A a) (A a') (B b) (B b') =
        H.form χ (A a) (A a') * H.form χ (B b) (B b') -
        H.form χ (A a) (B b) * H.form χ (A a') (B b') +
        H.form χ (A a) (B b') * H.form χ (A a') (B b) :=
    Shared.Flow.Wick.four (H.form χ) (A a) (A a') (B b) (B b')
  change H.quadruple 1 (A a) (A a') (B b) (B b') =
    H.quadruple ψ (A a) (A a') (B b) (B b') at eq
  rw [four, four, tests.1 a ha b hb, tests.1 a' ha' b' hb', tests.1 a ha b' hb',
    tests.1 a' ha' b hb] at eq
  simp only [sub_eq_add_neg] at eq
  exact add_right_cancel (add_right_cancel eq)

end GroupOptimization.DeltaModularIP.Cut
end
