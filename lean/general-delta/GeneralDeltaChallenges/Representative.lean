import GeneralDeltaChallenges.Profile

/-! # Uniformly small representatives with a regular projection

In the finite replacement argument of c9bda9ed600fb6d0 the representative
retains the cap bound on the records, regularity of the projection and
the entire comparison profile. The number of labels may change.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Panel

def Representatives : Prop :=
  ∀ D t : ℕ, ∃ n : ℕ, ∀ {X : Type} [Fintype X] (P : Panel X t),
    P.Bounded D → Binary.Regular P.side.space →
    ∃ (X' : Type) (_ : Fintype X') (P' : Panel X' t),
      P'.Bounded D ∧ Binary.Regular P'.side.space ∧ P'.profile = P.profile ∧ Nat.card X' ≤ n

end GroupOptimization.GeneralDeltaIP.Panel
