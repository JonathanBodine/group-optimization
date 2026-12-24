module

public import Mathlib
public import GroupOptimization.Circuits.Rational

/-!
# Theorems 1.3 and 5.1 · Charged weight in real and integral decompositions

An integral vector γ represents the common reduction of 3F modulo three.
All indexing sets are finite. A repeated ray is permitted, as are weights
equal to zero. The constants in the two statements precede all the data.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix
open scoped Classical

variable {ι κ : Type} {n : ℕ}

/-- The subset of the matrix hypotheses of thm:mass required for rounding.
Only maximal minors enter this step, and the residue may be zero. -/
structure RoundingRows (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (γ : Fin n → ℤ) : Prop where
  identityRows : ∀ j, ∃ i, ∀ y, (realMat D *ᵥ y) i = y j
  minor : ∀ f : Fin n → ι ⊕ κ, |(((realMat D).fromRows F).submatrix f id).det| ≤ 1
  residue : ∀ i j, ∃ t : ℤ, 3 * F i j = (γ j : ℝ) + 3 * t

/-- Membership in the closed support face of x in the cone Dy ≥ 0. -/
def OnSupportFace (D : Matrix ι (Fin n) ℤ) (x y : Fin n → ℝ) : Prop :=
  0 ≤ realMat D *ᵥ y ∧ ∀ i, (realMat D *ᵥ x) i = 0 → (realMat D *ᵥ y) i = 0

/-- The slab box in thm:mass, in the original sign convention of F. -/
def InQ3 (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ (realMat D *ᵥ y) i ∧ (realMat D *ᵥ y) i ≤ 1) ∧
  (∀ i, -(1 / 3 : ℝ) ≤ (F *ᵥ y) i ∧ (F *ᵥ y) i ≤ 2 / 3)

/-- The first structural bound excludes all targets of residue two. -/
def TargetResidue (γ r : Fin n → ℤ) : Prop := (3 : ℤ) ∣ γ ⬝ᵥ r - 2

def Charged (γ r : Fin n → ℤ) : Prop := ¬ (3 : ℤ) ∣ γ ⬝ᵥ r

/-- The block M₀ of tight and loose rows. -/
def stacked (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) :=
  (realMat D).fromRows F

/-- The loss is nonnegative on the entire displacement cone. -/
def ConePrice (D : Matrix ι (Fin n) ℤ) (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ x, 0 ≤ realMat D *ᵥ x → 0 ≤ L x

/-- There is no integral point in the slab of residue 2 and loss at most one. -/
def NoCheapTarget (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (γ : Fin n → ℤ) (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ w : Fin n → ℤ, InQ3 D F (realVec w) → TargetResidue γ w → 1 < L (realVec w)

variable [Fintype ι]

/-- Primitive integral generator of an extreme ray of the position cone. -/
def PositionRay (D : Matrix ι (Fin n) ℤ) (r : Fin n → ℤ) : Prop :=
  Circuit (columns D) (D *ᵥ r) ∧ 0 ≤ D *ᵥ r

/-- The precise use of thm:integral in §8. The sum is integral and in K
by construction, and multiplicity is counted by the multiset filter. -/
def IntegralWeightBound (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (γ : Fin n → ℤ) (R : ℕ) : Prop :=
  ∀ s : Multiset (Fin n → ℤ), (∀ r ∈ s, PositionRay D r) →
    (∀ i, |(stacked D F *ᵥ realVec s.sum) i| ≤ 13) →
    (∀ w : Fin n → ℤ, OnSupportFace D (realVec s.sum) (realVec w) →
      InQ3 D F (realVec w) → ¬ TargetResidue γ w) →
    (s.filter (Charged γ)).card ≤ R

/-- All matrix hypotheses of Theorem 1.3, including minors of every order.
The row and column selectors can repeat indices, which contributes zero. -/
structure MassRows (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (γ : Fin n → ℤ) : Prop where
  loose : Nonempty κ
  identityRows : ∀ j, ∃ i, ∀ y, (realMat D *ᵥ y) i = y j
  minors : ∀ (s : ℕ) (I : Fin s → ι ⊕ κ) (J : Fin s → Fin n),
    |((stacked D F).submatrix I J).det| ≤ 1
  residue : ∀ i j, ∃ t : ℤ, 3 * F i j = (γ j : ℝ) + 3 * t
  nonzero : ∃ j, ¬ (3 : ℤ) ∣ γ j

/-- The geometric, loss and exclusion hypotheses of Theorem 1.3. -/
structure MassData (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (γ : Fin n → ℤ) (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (z : Fin n → ℝ) : Prop where
  rows : MassRows D F γ
  price : ConePrice D L
  feasible : InQ3 D F z
  loss : L z ≤ 2
  excluded : NoCheapTarget D F γ L

/-- Theorem 5.1 (thm:integral). Multiset cardinality counts repeated rays. -/
def IntegralDecompositions : Prop :=
  ∃ R : ℕ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ),
    MassRows D F γ → IntegralWeightBound D F γ R

/-- Theorem 1.3 (thm:mass). The bound is uniform over all the instances,
and controls the charged terms of every nonnegative representation of z. -/
def WeightOfChargedCircuits : Prop :=
  ∃ R : ℕ, 2 ≤ R ∧ ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ)
    (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (z : Fin n → ℝ), MassData D F γ L z →
    ∀ {τ : Type} [Fintype τ] (r : τ → Fin n → ℤ) (w : τ → ℝ), 0 ≤ w →
      (∀ i, 0 < w i → PositionRay D (r i)) →
      (∑ i, w i • realVec (r i)) = z →
      (∑ i, if Charged γ (r i) then w i else 0) ≤ (R : ℝ)

end GroupOptimization.TrimodularIP
