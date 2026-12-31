import GeneralDeltaChallenges.Trace

/-! # Local bounds in trace coordinates

For the bounded wing in c9bda9ed600fb6d0, a regular left projection of
the input controls both the private cost and the comparison trace rank.
-/

namespace GroupOptimization.GeneralDeltaIP.Trace

def LocalBounds : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {t b : ℕ}
    (A : Side (ZMod 2) X (Fin t)) (B : Side (ZMod 2) Y (Fin t))
    (R : Side (ZMod 2) X (Fin b)) (S : Side (ZMod 2) Y (Fin b)),
    Binary.Regular (glue R S) →
    Binary.codimSum (glue A B) (glue R S) = Binary.regularCost (glue A B) →
    Binary.Regular A.space →
    Binary.codimSum A.privateSpace R.privateSpace ≤ t ∧ b ≤ 4 * t

end GroupOptimization.GeneralDeltaIP.Trace
