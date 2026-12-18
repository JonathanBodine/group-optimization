import GroupOptimization.GroupConstrainedIP.Lemmas.Displacement.Shift
import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Data

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open Assembly Signed Circuits Ports ResiduePatterns

variable {n b k : ℕ}

/-- Standing hypotheses of the proof of Theorem 1.1 after Corollary 2.4 and Theorem 5.1.
The zero-column case has already been settled by substitution. -/
def CenteredTree (I : Center.Data) (S : SignedTree I.n b k) :=
  1 ≤ I.n ∧ I.problem.Centered ∧ TotallyUnimodular I.sys.T ∧ S.Valid ∧
  (∀ z, I.sys.T *ᵥ z = 0 ↔ S.Matched z) ∧ (∀ z, realMat I.sys.T *ᵥ z = 0 ↔ S.Matched z)

end GroupOptimization.GroupConstrainedIP
