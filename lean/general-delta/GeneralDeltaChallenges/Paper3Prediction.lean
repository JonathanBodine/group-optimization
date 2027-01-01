import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Set.Card

/-! # Lemma 3.11. Two disjoint column bases over an arbitrary field -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Matrix
open scoped Classical

/-- Row independence on each of two disjoint column sets is expressed
by the two restricted matrices having full row rank. -/
def Prediction : Prop :=
  ∀ {K R C : Type} [Field K] [Fintype R] [Fintype C] (M : Matrix R C K) (r₀ : ℕ),
    (∀ (I : Set R) (A B : Set C), I.ncard = r₀ → Disjoint A B →
      (M.submatrix (Subtype.val : I → R) (Subtype.val : A → C)).rank = r₀ →
      (M.submatrix (Subtype.val : I → R) (Subtype.val : B → C)).rank ≠ r₀) →
    ∃ E : Matrix R C K, E.rank ≤ 3 * (r₀ - 1) ∧
      ∀ i, (Function.support ((M - E).row i)).ncard ≤ 1

end GroupOptimization.GeneralDeltaIP.Paper.S3
