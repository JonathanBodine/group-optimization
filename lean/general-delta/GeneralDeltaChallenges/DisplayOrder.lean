import GeneralDeltaChallenges.DisplayTree
import GeneralDeltaChallenges.BagPacking
import GeneralDeltaChallenges.Regularity

/-! # The order of each branch of a signed display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open GroupConstrainedIP

def branch {n b k : ℕ} (S : SignedTree n b k) (home : Fin n → Fin b) (j : Fin k) :=
  Finset.univ.filter fun i ↦ home i ∈ S.tree.branch j

def Width : Prop :=
  ∀ {r n b k : ℕ} {A : Matrix (Fin r) (Fin n) ℤ} {S : SignedTree n b k}
    {home : Fin n → Fin b}, Model A S → Packing.Owns S home →
    ∀ j, Binary.cutOrder (Binary.rowSpace A) (↑(branch S home j)) ≤ 2

end GroupOptimization.GeneralDeltaIP.DisplayTree
