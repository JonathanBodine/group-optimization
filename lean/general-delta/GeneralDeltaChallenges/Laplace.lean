import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Choose.Basic

/-! # The two-block Laplace estimate in fact 4970cce357ec2835(2)

Bound the determinant of a column concatenation by the maximal minors
of each block and the number of ways to split the rows. Neither block
is required to have positive width.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Intersection

open Matrix

def Laplace : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (X : Matrix (A ⊕ B) A ℚ) (Y : Matrix (A ⊕ B) B ℚ) (x y : ℚ),
    0 ≤ x → 0 ≤ y →
    (∀ e : A → A ⊕ B, |(X.submatrix e id).det| ≤ x) →
    (∀ e : B → A ⊕ B, |(Y.submatrix e id).det| ≤ y) →
    |(fromCols X Y).det| ≤
      (Nat.choose (Fintype.card A + Fintype.card B) (Fintype.card A) : ℚ) * x * y

end GroupOptimization.GeneralDeltaIP.Intersection
