import GeneralDeltaIP.RegularAdvance.Results
import GeneralDeltaIP.RegularExact.Results
import GeneralDeltaIP.RegularHop.Results
import GeneralDeltaIP.RegularHopLoop.Results

/-! # Constructive regular comparison without a supplied witness -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

theorem recoveryStep : RecoveryStep := by
  intro b ih
  rw [budget]
  exact iterateHop b _ (hopOfSearch b _ (searchOfLower b _ ih))

theorem recovery : Recovery := by
  intro b
  induction b with
  | zero => exact exact_ok
  | succ b ih => exact recoveryStep b ih

theorem explicit_ok : Explicit := explicitOfRecovery recovery

end GroupOptimization.GeneralDeltaIP.RecoverRegular
