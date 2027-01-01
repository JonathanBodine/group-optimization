import GeneralDeltaChallenges.AstraApproximation

/-! # Corollary 3.2. Existence and uniform use of the constants in A and B. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)



/-- Includes the two existence assertions. The last conjunct quantifies
over any witnesses of the bounds in A and B. -/
def Consequence : Prop := NearRegular ∧ Approximation ∧ BoundedApproximation

end GroupOptimization.GeneralDeltaIP.Astra.Approx
