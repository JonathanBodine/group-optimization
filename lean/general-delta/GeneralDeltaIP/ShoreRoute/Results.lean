import GeneralDeltaIP.ShoreRoute.Proofs
import GeneralDeltaIP.ShoreShift.Results
import GeneralDeltaIP.ShoreSpectrum.Results

/-! # Uniform construction of the signed product and the remaining pricing step -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

theorem signedProgram : SignedProgram := signedProgramOf shiftBound

theorem generalRoute : GeneralRoute := generalRouteOf signedProgram

end GroupOptimization.GeneralDeltaIP.Shore
