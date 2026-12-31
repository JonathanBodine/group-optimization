import GeneralDeltaIP.PortSubstitute.Reduce
import GeneralDeltaIP.PortCollapse.Results
import GeneralDeltaIP.PortIntegral.Results

/-! # Full-minor transfer and normalized spectra for one private block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

theorem substitute : Substitute := substituteOf collapse

theorem spectra : Spectra := spectraOf substitute

end GroupOptimization.GeneralDeltaIP.PortMinor
