import GeneralDeltaChallenges.RankError
import GeneralDeltaChallenges.Replication

/-! # Uniform rank error in binary charts of capped rational spaces

The comparison of 50ebfa2a14f2a9af gives an equivalent formulation of
bounded distance at each cap. This statement concerns existence only.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.RankError

open Saturation

/-- Rank error in every identity chart presented as a saturated reduction. -/
def ByRank (D a : ℕ) : Prop :=
  ∀ {r s : ℕ} (L : Submodule ℚ (Fin r ⊕ Fin s → ℚ)) (A : Matrix (Fin r) (Fin s) (ZMod 2)),
    Cap.AtMost L D → modTwo L = graph A → mu A ≤ a

def ChartBound : Prop :=
  (∀ D a, ByRank D a → ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
    Cap.AtMost L D → d₂ L ≤ a) ∧
  (∀ D a, (∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
    Cap.AtMost L D → d₂ L ≤ a) → ByRank D (2 * a)) ∧
  (∀ D, BoundedDistanceAt D ↔ ∃ a, ByRank D a)

end GroupOptimization.GeneralDeltaIP.RankError
