import GeneralDeltaChallenges.FlowEqualityGuard

/-! # Site packing of obstructions with a common point of access -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open DirectedPaths Finset
open scoped Classical

variable {U : Type}

def Dom [DecidableEq U] (D : Digraph U) (S X : Finset U) (w v : U) :=
  Access D S X v ∧ ¬ Access D S (insert w X) v

def DominatorGuard : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (S : Finset (State V))
    (X : Finset V) (p : ℕ), (lift (Set.range f)).Pack univ p →
    ∃ Y : Finset V, Y.card ≤ 7*(p+1) ∧
      ∀ (w x y : State V), Edge (directed f) x y →
        Dom (directed f) S (both X) w x → Dom (directed f) S (both X) w y →
        Access (directed f) S (both (X ∪ Y)) x → False

end GroupOptimization.GeneralDeltaIP.Flow.Equality
