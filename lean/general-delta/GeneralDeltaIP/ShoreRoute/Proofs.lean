import GeneralDeltaChallenges.ShoreShift
import GeneralDeltaIP.ShoreProcess.Results
import GeneralDeltaIP.DisplayRoute.Results

/-! # Pricing with a product of signed comparisons suffices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

theorem signedProgramOf (sh : Shift) : SignedProgram := by
  intro D a
  obtain ⟨q,d,e,run⟩ := fromOriginal D a
  refine ⟨q,d,e,?_⟩
  intro n p H z full cap near
  obtain ⟨t,y,exec,calls,time,bits,R,rep,budget⟩ := run H z full cap near
  obtain ⟨B,hB,cost⟩ := sh _ _ _ _ _ rep
  exact ⟨t,y,exec,calls,time,bits,B,hB,(codimSum_triangle _ _ _).trans
    (Nat.add_le_add budget cost)⟩

theorem generalRouteOf (finder : SignedProgram) : GeneralRoute := by
  intro price
  apply afterComparison
  intro D hd a
  have base := Gain.convertPricing _ _ D D (finder D a) (price D hd a)
  exact (Gain.centerPrice D D a base).narrow

end GroupOptimization.GeneralDeltaIP.Shore
