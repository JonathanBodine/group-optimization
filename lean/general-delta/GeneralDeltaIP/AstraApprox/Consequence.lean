import GeneralDeltaChallenges.AstraConsequence
import GeneralDeltaIP.AstraApprox.Theorem
import GeneralDeltaIP.AstraApprox.Corollary

/-! # Corollary 3.2. Apply A, then use B at the resulting uniform bound. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)



theorem consequence : Consequence :=
  ⟨nearRegular, approximation, Corollary.boundedOf⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx
