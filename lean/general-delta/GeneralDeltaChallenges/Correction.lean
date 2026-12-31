import GeneralDeltaChallenges.Motions

/-!
# Correcting labels at a fixed motion

At each permitted trace, the differences of attainable labels at
the prescribed value generate a subgroup containing all private labels.
The trace budget leaves room for doubling the requested motion.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

def ArmCorrection : Prop :=
  ∀ {G : Type} [AddCommGroup G] {A : Arm G} {m J : ℕ} (M : Motion A m J),
    A.Quiet → ∀ t ∈ M.space, Box (J + 1) t →
      let X := {a : G | A.Attains t a (M.price t).2}
      A.privateGroup ≤ AddSubgroup.closure {x | ∃ u ∈ X, ∃ v ∈ X, x = u - v}

end GroupOptimization.GeneralDeltaIP.Packing
