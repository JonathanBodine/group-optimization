import GeneralDeltaChallenges.BitPrograms
import GeneralDeltaChallenges.RegularFromCap

/-! # Testing for cap one without an a priori cap bound -/

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open GroupSFM.Machine

def UnitCode : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
    BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
    BitData src (fun i ↦ .bit (decide (Cap.rho (Cap.rowSpace (H i)) = 1)))

end GroupOptimization.GeneralDeltaIP.DisplayTree
