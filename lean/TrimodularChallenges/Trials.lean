module

public import TrimodularChallenges.UnitProgram

/-! # Lemmas 3.4 and 3.5 · Price search and threshold testing -/

@[expose] public section
noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix IP Polyhedra GroupConstrainedIP GroupSFM.Machine
open scoped Classical

/-- Lemma 3.4. The algorithm receives the box, objective, threshold, u, v
and tight basis. The real loss form is only a hypothesis. In the last
branch the price system is the original one, indexed by the tight rows. -/
def InnerPriceTest : Prop :=
  ∀ T : ℕ, 2 ≤ T → ∃ (program : ICode) (d e : ℕ),
    ∀ {m n : ℕ} (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ)
      (u : Fractions n) (v : Vec ℚ n) (B : Mat ℤ n n)
      (D : Matrix (X.Tight (fun j ↦ (v j : ℝ))) (Fin n) ℤ)
      (a γ : Vec ℤ n) (L : (Fin n → ℝ) →ₗ[ℝ] ℝ),
    let U : Fin n → ℝ := fun j ↦ u.val j
    let V : Fin n → ℝ := fun j ↦ v j
    let F := realMat (X.looseMatrix V) * (realMat B)⁻¹
    let z := realMat B *ᵥ (U - V)
    let input := Value.pair (X.encoded w) (.pair (.rat t)
      (.pair (.fractions u) (.pair (.rats v) (.integerMatrix B))))
    LinearIndependent ℝ (realMat X.Q).col → (∀ f : Fin n → Fin m, |(X.Q.submatrix f id).det| ≤ 3) →
    X.LPQuery w t U → X.Vertex V → (∃ b, B = X.basis V b) →
    X.Coordinates V B D a 3 → MassRows D F γ →
    ConePrice D L → L z ≤ 2 →
    (∀ y : Fin n → ℤ, InQ3 D F (realVec y) → TargetResidue γ y → L (realVec y) ≤ 1 →
      ∃ x, realVec x = V + (realMat B)⁻¹ *ᵥ realVec y ∧ X.Qualifies w t x) →
    Runs program d e (input.words + input.width) input (fun out ↦
      (∃ x, out = withResult (.pair (.bit true) (.integerVector x)) ∧ X.Qualifies w t x) ∨
      (∃ α, out = withResult (.pair (.bit false) (.integerVector α)) ∧ X.MarginOne U w t α) ∨
      (out = noResult ∧ (¬ ∃ c, Prices D γ z T c) ∧
        ∀ R, WeightBoundAt R → R ≤ T → ∃ x, X.Qualifies w t x))

/-- Lemma 3.5. One program for all trials, with exponents uniform up to
each chosen bound. The first pair of registers supplies the two machine
units. A negative answer is always sound. A positive answer is exact
once the trial reaches a valid bound of Theorem 1.3. -/
def ThresholdTrial : Prop :=
  ∃ program : ICode, ∀ bound : ℕ, ∃ d e : ℕ, ∀ {m n : ℕ}
    (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (T : ℕ), 2 ≤ T → T ≤ bound →
    (overQ X.Q).rank = n → RankMinors X.Q 3 →
    Runs program d e (m + n + (X.encoded w).width + (Value.rat t).width)
      (.pair (.pair (.idx 1) (.rat 1)) (.pair (X.encoded w) (.pair (.rat t) (.idx T))))
      (fun out ↦ ∃ b, out = .bit b ∧
        (b = false → ¬ ∃ x, X.Qualifies w t x) ∧
        ∀ R, WeightBoundAt R → R ≤ T → (b = true ↔ ∃ x, X.Qualifies w t x))

end GroupOptimization.TrimodularIP
