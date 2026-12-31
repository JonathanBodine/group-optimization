import GeneralDeltaChallenges.RecoverIP

/-! # An IP solver under a bounded distance to binary graph tensions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverGraph

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Gain.Reading Saturation Actual
open scoped Classical

def GraphicDistanceIP : Prop :=
  ∀ D b, 0 < D →
    SolvesOn fun I ↦ I.Promised D ∧ near (modTwo (readings ℚ I.A)) b

end GroupOptimization.GeneralDeltaIP.RecoverGraph
