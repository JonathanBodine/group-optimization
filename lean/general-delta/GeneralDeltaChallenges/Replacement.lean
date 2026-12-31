import GeneralDeltaChallenges.Profile

/-! # Exchanging the left side of an exact cut

The determinant records preserve the spectrum. The comparison data
preserve the optimum sum of codimensions. A minimum obstruction can
therefore use a shortest panel having the same profile.
-/

namespace GroupOptimization.GeneralDeltaIP.Panel

open Binary Cap Saturation

def Replacement : Prop :=
  ∀ {X X' Y : Type} [Fintype X] [Fintype X'] [Fintype Y] {t D : ℕ}
    (P : Panel X t) (P' : Panel X' t) (Q : Panel Y t),
    P.Bounded D → P'.Bounded D → Regular P.side.space → Regular P'.side.space →
    P.profile = P'.profile → Q.Exterior →
      spectrum (P.join Q) = spectrum (P'.join Q) ∧
      regularCost (modTwo (P.join Q)) = regularCost (modTwo (P'.join Q))

end GroupOptimization.GeneralDeltaIP.Panel
