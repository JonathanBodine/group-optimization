import GeneralDeltaChallenges.SignedExtension
import Challenges.GroupConstrainedIP.TreeEncoding

/-! # A signed display of a binary kernel -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Matrix GroupSFM.Machine GroupConstrainedIP

def Model {r n b k : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) (S : SignedTree n b k) : Prop :=
  S.Valid ∧ BinaryTree S ∧
    ∀ z, BinaryProjection S z ↔ A.map (Int.castRingHom (ZMod 2)) *ᵥ z = 0

/-- Both machine units are supplied, including when the input has no nonzero entry. -/
def Build : Prop :=
  ∃ (q : ICode) (d e C : ℕ), ∀ (r n : ℕ) (A : Matrix (Fin r) (Fin n) ℤ),
    1 ≤ n → A.IsTotallyUnimodular →
    Runs q d e (r+n) (.pair (.pair (.idx 1) (.rat 1)) (.pair (.idx n) (.integerMatrix A)))
      fun v ↦ ∃ (b k : ℕ) (S : SignedTree n b k),
        b ≤ C*n ∧ (∑ u, S.cols u) ≤ C*n ∧ Model A S ∧ v = S.encode

end GroupOptimization.GeneralDeltaIP.DisplayTree
