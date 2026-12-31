import GeneralDeltaChallenges.Pricing
import Challenges.GroupConstrainedIP.Relaxation

/-!
# Bounded binary equations by a change of row basis

The cap concerns primitive full minors. Even when the displayed equations
have a large common content, a pivot and a scalar depending only on the cap
suffice. The change leaves the box, group data and objective untouched.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Normal

open Polyhedra Matrix IP Pricing

/-- Replace just the equations. Dimensions, pins, labels and costs are
definitionally the same on both sides. -/
abbrev replaceEquations (I : Center.Data) (T : Mat ℤ I.p I.n) (b : Vec ℤ I.p) :
    Center.Data :=
  { I with sys := { I.sys with T := T, b := b } }

/-- An exact change of equations. The transformed right-hand side may
fail the integrality or size test. Either failure certifies infeasibility. -/
def Reduction : Prop :=
  ∀ {D g a : ℕ} {I : Center.Data}, Eligible D g a I →
    ∃ (J : Fin I.p → Fin I.n) (T : Mat ℤ I.p I.n),
      let B := I.sys.T.submatrix id J
      let d := (D.factorial : ℚ) • ((overQ B)⁻¹ *ᵥ intVec ℚ I.sys.b)
      B.det ≠ 0 ∧
      overQ T = (D.factorial : ℚ) • ((overQ B)⁻¹ * overQ I.sys.T) ∧
      (∀ i j, |T i j| ≤ ((D.factorial * D : ℕ) : ℤ)) ∧
      Cap.rowSpace T = Cap.rowSpace I.sys.T ∧
      (∀ b : Vec ℤ I.p, Eligible D g a (replaceEquations I T b)) ∧
      (∀ b : Vec ℤ I.p, intVec ℚ b = d →
        (∀ x, T *ᵥ x = b ↔ I.sys.T *ᵥ x = I.sys.b) ∧
        (∀ z, (replaceEquations I T b).problem.Correct z ↔ I.problem.Correct z)) ∧
      (¬ (∃ b : Vec ℤ I.p, intVec ℚ b = d ∧
        ∀ i, |b i| ≤ ((I.n * (D.factorial * D) : ℕ) : ℤ)) →
          I.problem.Correct .infeasible)

end GroupOptimization.GeneralDeltaIP.Normal
