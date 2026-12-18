import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Lemmas.TreeData

/-!
# Theorem 5.1. Signed decomposition
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra StarRefinement Assembly Signed Circuits Matrix

/-- Theorem 5.1 (Signed decomposition).
For a TU matrix with at least one column, construct in deterministic polynomial bit time a tree of
circulation, tension and rank-at-most-five TU kernels with linearly many nodes and occurrences.
Its matched vectors project exactly to the integer and real kernels. -/
theorem signedDecomposition :
    ∃ (code : ICode) (c d C : ℕ), ∀ (p N : ℕ) (T : Mat ℤ p N), 1 ≤ N →
      TotallyUnimodular T → ∃ (b k : ℕ) (tree : SignedTree N b k) (t : Cost),
        -- The separate column count preserves N even when the matrix has no rows.
        IExec code (.pair (.idx N) (.integerMatrix T)) t tree.encode ∧
        -- TU entries are 0 or ±1. Polynomial time and width give polynomial bit cost here.
        t.calls = 0 ∧ t.time ≤ (p + N + 2)^c ∧ t.bits ≤ (p + N + 2)^d ∧
        b ≤ C * N ∧ (∑ u, tree.cols u) ≤ C * N ∧ tree.Valid ∧
        (∀ z, T *ᵥ z = 0 ↔ tree.Matched z) ∧
        (∀ z, realMat T *ᵥ z = 0 ↔ tree.Matched z) := by
  sorry

end GroupConstrainedIP

end GroupOptimization
