import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.TreeData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open StarRefinement Assembly

/-- Lemma A.1. Read the column count, connectivity stage, TU matrix and one mask
per marked triangle. -/
def separationInput {p n k : ℕ} (A : Mat ℤ p n) (s : ℕ) (T : Fin k → Finset (Fin n)) : Value :=
  .pair (.pair (.idx n) (.idx s)) (.pair (.integerMatrix A) (.vec k fun i ↦ .mask (T i)))

/-- Lemma A.1. A false bit reports that no separation exists. Otherwise the mask
specifies one side, leaving every marked triangle entirely on one side. -/
def SeparationReply {p n k : ℕ} (A : Mat ℤ p n) (s : ℕ) (T : Fin k → Finset (Fin n))
    (out : Value) :=
  (out = noResult ∧ ∀ X, ¬Separation A s X) ∨
  ∃ X, out = withResult (.mask X) ∧ Separation A s X ∧ ∀ i, T i ⊆ X ∨ T i ⊆ Xᶜ

/-- Lemma A.1 (Finding a separation). In polynomial time find a separation at the current
stage that keeps every marked triangle intact, or report that no separation exists. -/
theorem findingSeparation :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n k s : ℕ) (A : Mat ℤ p n) (T : Fin k → Finset (Fin n)),
      TotallyUnimodular A → s ≤ 2 → CompleteBelow A s → (k ≠ 0 → s = 2) →
      (∀ i, Triangle A (T i)) → Pairwise (fun i j ↦ Disjoint (T i) (T j)) →
      Runs q d e (p+n+k) (separationInput A s T) (SeparationReply A s T) := by
  sorry

/-- Lemma A.2. Keep the selected columns and append the nonzero vectors of the intersection
in any order. The two lists may differ in order. Before the history step of Lemma A.3,
match equal displayed binary vectors and permute the appended columns accordingly.
Each vector occurs once, so this gives a common marker order for both TU matrices. -/
def Piece {p n : ℕ} (A : Mat ℤ p n) (X : Finset (Fin n)) (out : Value) :=
  ∃ (m r : ℕ) (f : Fin m → Vec Binary p) (B : Mat ℤ r (X.card + m)),
    RepresentsPiece A X f B ∧
    out = .pair (.vec m fun i ↦ .vec p fun j ↦ .bit (decide (f i j ≠ 0))) (.integerMatrix B)

/-- Lemma A.2 (Representing a separation). After earlier stages, construct TU
representations for both new binary pieces in polynomial time. -/
theorem representingSeparation :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n s : ℕ) (A : Mat ℤ p n) X,
      TotallyUnimodular A → s ≤ 2 → CompleteBelow A s → Separation A s X →
      Runs q d e (p+n) (.pair (.integerMatrix A) (.mask X)) fun out ↦
        ∃ a b, out = .pair a b ∧ Piece A X a ∧ Piece A Xᶜ b := by
  sorry

/-- Lemma A.3 (Binary decomposition). Separate successively at connectivity 0, 1 and 2
in polynomial time, keeping earlier markers intact. The resulting linear size tree has
irreducible TU pieces, surjective marker restrictions and the exact binary projection. -/
theorem binaryDecomposition :
    ∃ (q : ICode) (d e C : ℕ), ∀ (p n : ℕ) (A : Mat ℤ p n), 1 ≤ n → TotallyUnimodular A →
      Runs q d e (p+n) (.pair (.idx n) (.integerMatrix A)) fun out ↦
        ∃ (b k : ℕ) (S : SignedTree n b k), out = S.encode ∧ b ≤ C*n ∧
          (∑ u, S.cols u) ≤ C*n ∧ ThreeStages A S ∧ BinaryTree S ∧
          (∀ u, ∃ (r : ℕ) (M : Mat ℤ r (S.cols u)), S.display u = .matrix r M ∧
            TotallyUnimodular M ∧ CompleteBelow M 3 ∧
            ∀ j f, S.slot u j = .triple f → Triangle M (Finset.univ.image f)) ∧
          ∀ z, BinaryProjection S z ↔ A.map (Int.castRingHom Binary) *ᵥ z = 0 := by
  sorry

end GroupOptimization.GroupConstrainedIP
