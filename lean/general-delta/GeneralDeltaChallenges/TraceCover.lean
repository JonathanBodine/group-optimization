import GeneralDeltaChallenges.Mirror

/-!
# Covering the trace of a walk by boundedly many balls

The cover and the walk refer to the same induced subgraph. Only
the set of visited vertices is needed in the inductive removal.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

def TraceCover : Prop :=
  ∀ {V : Type} {G : Mirror V} {S : Finset V} {u v : V} {n : ℕ}, G.Walk S n u v →
    ∀ m b : ℕ, n ≤ m * b →
      ∃ X C : Finset V, X ⊆ S ∧ C ⊆ S ∧ G.Walk X n u v ∧ C.card ≤ m + 1 ∧
        ∀ w ∈ X, ∃ c ∈ C, G.Near S b c w

end GroupOptimization.GeneralDeltaIP.Gain
