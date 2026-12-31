import GeneralDeltaIP.PathHit.Basic
import GeneralDeltaIP.PathLaminar.Results
import GeneralDeltaIP.PathDeep.Results

/-! # A transversal for paths of one correction class -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathHit

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

theorem four : Four := four_of laminar deepest

end GroupOptimization.GeneralDeltaIP.PathHit
