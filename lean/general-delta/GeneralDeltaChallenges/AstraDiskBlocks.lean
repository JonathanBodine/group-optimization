import GeneralDeltaChallenges.Paper3Prediction

/-! # 8.2. Disjoint nonsingular blocks and row sparsity -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Matrix Function
open scoped Function
open scoped Classical

variable {K R C : Type} [Field K] [Fintype R] [Fintype C]

def blocks (A : Matrix R C K) (q t : ℕ) : Prop :=
  ∃ (I : Set R) (S : Fin q → Set C), I.ncard = t ∧ Pairwise (Disjoint on S) ∧
    ∀ j, (S j).ncard = t ∧
      (A.submatrix (Subtype.val : I → R) (Subtype.val : S j → C)).rank = t

/-- The two implications are uniform over witnesses and corrections. -/
def DisjointBlocks : Prop :=
  ∀ {K R C : Type} [Field K] [Fintype R] [Fintype C] (A : Matrix R C K)
    {q t : ℕ}, 1 ≤ q → blocks A q t →
    (∀ B : Matrix R C K, (∀ i, (support (B.row i)).ncard < q) → t ≤ q * (A-B).rank) ∧
    (¬ blocks A q (t+1) → ∃ B : Matrix R C K,
      (∀ i, (support (B.row i)).ncard < q) ∧ (A-B).rank ≤ (q+1)*t)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
