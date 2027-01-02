module

public import TrimodularChallenges.Bits
public import TrimodularChallenges.Gains

/-!
# Inner price search at a denominator-three vertex (Lemma 3.4)

The implication from infeasibility to existence applies once the trial
reaches the absolute bound or the number of price coordinates. In the
second case unit prices already preclude infeasibility.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix
open scoped Classical

/-- The assertion inside the existential quantifier of Theorem 1.3. -/
def WeightBoundAt (R : ℕ) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ)
    (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (z : Fin n → ℝ), MassData D F γ L z →
    ∀ {τ : Type} [Fintype τ] (r : τ → Fin n → ℤ) (w : τ → ℝ), 0 ≤ w →
      (∀ i, 0 < w i → PositionRay D (r i)) →
      (∑ i, w i • realVec (r i)) = z →
      (∑ i, if Charged γ (r i) then w i else 0) ≤ (R : ℝ)

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- The inequalities (prices), including the upper truncation. -/
structure Prices (D : Matrix ι (Fin n) ℤ) (γ : Fin n → ℤ) (z : Fin n → ℝ)
    (T : ℕ) (c : ι → ℝ) : Prop where
  lower : 0 ≤ c
  upper : ∀ i, c i ≤ 1
  budget : c ⬝ᵥ (realMat D *ᵥ z) ≤ (T : ℝ)
  cover : ∀ r, PositionRay D r → Charged γ r → 1 ≤ c ⬝ᵥ realVec (D *ᵥ r)

namespace UnitBox

/-- The third outcome certifies emptiness of the *exact* price system.
The validity of the positive answer for a sufficiently large trial
parameter is a separate implication. -/
def InnerAnswer (X : UnitBox ι n) (u : Fin n → ℝ) (ℓ : Fin n → ℤ) (t : ℤ)
    {δ : Type} [Fintype δ] (D : Matrix δ (Fin n) ℤ) (γ : Fin n → ℤ) (z : Fin n → ℝ)
    (T : ℕ) : Option ((Fin n → ℤ) ⊕ (ι → ℤ)) → Prop
  | some a => X.PointOrCut u ℓ t a
  | none => (¬ ∃ c, Prices D γ z T c) ∧
    ∀ R, WeightBoundAt R → (R ≤ T ∨ Nat.card δ ≤ T) → ∃ x, X.Qualifies ℓ t x

end UnitBox

end GroupOptimization.TrimodularIP
