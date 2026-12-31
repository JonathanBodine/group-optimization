import GeneralDeltaChallenges.RegularCompress

/-! # Regularity after restoring a compressed shore -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Binary

def ExpandRegular : Prop :=
  ∀ {n p : ℕ} {U : Space n} {S : Finset (Fin n)} {F : Box n p} {R : Space (Sᶜ.card+p)},
    order U S ≤ 2 → Ports U S F → Regular (U.map (marking S (portsMap S F))) →
    Regular R → Covers 3 (U.map (send S F)) R → Regular (expand U S F R)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
