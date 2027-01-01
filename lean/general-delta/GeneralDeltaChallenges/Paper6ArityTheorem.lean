import GeneralDeltaChallenges.Paper6ArityDense
import GeneralDeltaChallenges.Paper6AritySparse
import GeneralDeltaChallenges.Paper6ArityArchive

/-! # Theorem 6.3, exact arity reduction and negative-cycle minor spectrum -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra Binary PortMinor
open Gain.Reading Stable.Clause
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-- Dense input conversion preserves the explicit physical matrix exactly.
Deleting the unused signed sites before reduction needs only a hypothesis
on private circuit images. The single batched algorithm writes all output
blocks and both full trace matrices. The simultaneous assembly preserves
the two rational spaces and gives the spectrum, including on any closed
portion of the original signed graph using the same replacement data. -/
def ArityReduction : Prop :=
  Splice.DenseInput ∧ Splice.SparseInput ∧
  Explicit.CompleteCode ∧ Explicit.ChartCode ∧ Charts.Both ∧
  Splice.Simultaneous ∧ Splice.Componentwise

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
