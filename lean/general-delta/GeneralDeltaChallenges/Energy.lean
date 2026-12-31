import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Energy of a determinant with independently signed columns

The algebraic part of the Determinant bound in c388fcad589b5103.
The bound on the signed determinants is an explicit input. Applications
to wings must supply it by realizing the choices as bounded minors.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

namespace Energy

variable {ι R : Type} [DecidableEq ι]

/-- Keep the columns of `M` outside `I`. At each position `j ∈ I`, use
the column `b j` if `j ∈ H`, and `a j` otherwise. -/
def columns (M : Matrix ι ι R) (I : Finset ι) (a b : ι → ι → R) (H : Finset ι) :
    Matrix ι ι R :=
  Matrix.of fun i j ↦ if j ∈ I then (if j ∈ H then b j i else a j i) else M i j

/-- The determinant for a subset of second choices. With inputs `a + b`
and `a - b`, that subset records the negative signs. -/
def coeff [Fintype ι] [CommRing R] (M : Matrix ι ι R) (I : Finset ι)
    (a b : ι → ι → R) (H : Finset ι) : R :=
  (columns M I a b H).det

end Energy

open Energy

/-- Clearing the averaging denominator gives an exact integer identity,
including for the empty set of variable columns. Integrality also bounds
the number of nonzero coefficient determinants. -/
def DeterminantEnergy : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (I : Finset ι)
    (a b : ι → ι → ℤ),
    let d := coeff M I a b
    let f := coeff M I (a + b) (a - b)
    (∑ H ∈ I.powerset, f H ^ 2) = 2 ^ I.card * ∑ H ∈ I.powerset, d H ^ 2 ∧
      ∀ D : ℕ, (∀ H ∈ I.powerset, |f H| ≤ (D : ℤ)) →
        (∑ H ∈ I.powerset, d H ^ 2) ≤ (D : ℤ) ^ 2 ∧
          (I.powerset.filter fun H ↦ d H ≠ 0).card ≤ D ^ 2

end GroupOptimization.GeneralDeltaIP
