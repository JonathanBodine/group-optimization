import GeneralDeltaChallenges.StableValue

/-! # Stable sets with prescribed membership on a set of vertices -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

/-- The answer is always feasible. When the pattern is impossible
there are no competing sets and the empty set is an allowed answer. -/
def pinned {V : Type} (G : Graph V) (A : Finset V) (w : V → ℤ) (P T S : Finset V) : Prop :=
  S ⊆ A ∧ Independent G S ∧ ∀ Y ⊆ A, Independent G Y → Y ∩ P = T →
    (∑ i ∈ Y, w i) ≤ ∑ i ∈ S, w i

end GroupOptimization.GeneralDeltaIP.Stable
