import GeneralDeltaChallenges.Restore
import GeneralDeltaChallenges.Minors

/-! # Compression of a TU shore of order at most one

The order-zero and order-one steps of c388fcad589b5103. Each step is
realized by a genuine rational coordinate minor. In this range no repair
is needed, so even the original distance can be retained.
-/

namespace GroupOptimization.GeneralDeltaIP.One

open Binary Cap Saturation

def Compression : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (X : Set ι) [Fintype X],
    AtMost (project L X) 1 → AtMost (sectionSpace L X) 1 → cutOrder L X ≤ 1 →
      ∃ (κ : Type) (_ : Fintype κ) (M : Submodule ℚ (κ → ℚ)), Minor L M ∧
        Nat.card κ ≤ Nat.card ↥(Xᶜ : Set ι) + cutOrder L X ∧
        Expansion (modTwo M) (modTwo L) ∧ d₂ L ≤ d₂ M

end GroupOptimization.GeneralDeltaIP.One
