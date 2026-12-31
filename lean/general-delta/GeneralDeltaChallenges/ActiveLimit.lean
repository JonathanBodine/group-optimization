import GeneralDeltaChallenges.Marked

/-!
# Disjoint words of nonzero value

A packing bound in the setting of 7ad1f34543c455c8. The two signs of
the value functional can each contribute fewer words than the size
of the residue group.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

def ActiveLimit : Prop :=
  ∀ {N h r M : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (c : Fin N → ℤ), 0 < M → NullValue T W c M →
    ∀ (m : ℕ) (f : Fin m → Fin N → ℤ),
      (∀ i, PositiveWord T univ (f i) ∧ c ⬝ᵥ f i ≠ 0) →
      (∀ a, ∑ i, f i a ≤ 1) → m < 2 * M^r

end GroupOptimization.GeneralDeltaIP.Gain
