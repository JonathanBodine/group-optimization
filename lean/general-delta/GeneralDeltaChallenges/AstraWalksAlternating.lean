import GeneralDeltaChallenges.FlowEqualityBorder
import GeneralDeltaChallenges.FlowEqualitySkew
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Appendix I. Character counts, Pfaffian transformations and codimension -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Wick Equality Matrix Finset
open scoped Classical

variable {K I J G : Type} [Field K]

def Characters : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G],
    Fintype.card (AddChar G ℂ) = Fintype.card G ∧
    ∀ x : G, x ≠ 0 → ∑ χ : AddChar G ℂ, χ x = 0

/-- A list records the total order of the indices. The block matrix has
T first in this order, independently of the names of the summands. -/
def Pfaffians : Prop :=
  ∀ {K : Type} [Field K] [CharZero K],
    (∀ {I : Type} [Fintype I] [DecidableEq I] (M U : Matrix I I K) (L : List I),
      Mᵀ = -M → L.Nodup → (∀ i, i ∈ L) →
      pf (fun i j ↦ (Uᵀ * M * U) i j) L = U.det * pf (fun i j ↦ M i j) L) ∧
    (∀ {I : Type} (M : Matrix I I K) (L R : List I),
      (∀ i ∈ L, ∀ j ∈ R, M i j = 0) →
      pf (fun i j ↦ M i j) (L ++ R) = pf (fun i j ↦ M i j) L * pf (fun i j ↦ M i j) R) ∧
    ∀ {I J : Type} [Fintype I] [DecidableEq I] (T : Matrix I I K) (F : Matrix I J K)
      (L : List I) (R : List J), Tᵀ = -T → IsUnit T.det → L.Nodup → (∀ i, i ∈ L) →
      pf (border T F.col) (L.map Sum.inr ++ R.map Sum.inl) =
        pf (fun i j ↦ T i j) L * pf (fun i j ↦ (Fᵀ * T⁻¹ * F) i j) R

/-- A and B list arbitrary spanning columns of the two subspaces.
The restriction matrix in these generating systems is Aᵀ M B. -/
def RankRestriction : Prop :=
  ∀ {K I J E H : Type} [Field K] [Fintype I] [Fintype J] [Fintype E] [Fintype H]
    (M : Matrix I J K) (A : Matrix I E K) (B : Matrix J H K) (s t : ℕ),
    Fintype.card I ≤ A.rank + s → Fintype.card J ≤ B.rank + t →
      M.rank ≤ s+t+(Aᵀ*M*B).rank ∧
      ((∀ x ∈ LinearMap.range A.mulVecLin, ∀ y ∈ LinearMap.range B.mulVecLin,
        x ⬝ᵥ M *ᵥ y = 0) → M.rank ≤ s+t)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
