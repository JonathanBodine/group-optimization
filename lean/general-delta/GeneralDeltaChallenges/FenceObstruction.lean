import GeneralDeltaChallenges.Segments

/-! # The remaining obstruction for the physical feedback bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

/-- A sufficiently large square fence on one sheet, with the stated
robustness for each surviving center, violates a packing bound. -/
def NoBoard : Prop :=
  ∀ p a : ℕ, ∃ b s : ℕ, 2 ≤ s ∧ ∀ {I V : Type} [Fintype V] [Fintype I]
    (f : I → Dart V) (R : Finset V), (lift (Set.range f)).Pack univ p →
    Limited (Values f) a → Persistent f R b → ¬ Board f R b 78 s

def BoardReduction : Prop := NoBoard → LongPath

end GroupOptimization.GeneralDeltaIP.Flow
