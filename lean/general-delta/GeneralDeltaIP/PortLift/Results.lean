import GeneralDeltaIP.PortStart.Results
import GeneralDeltaIP.PortFinish.Results
import GeneralDeltaIP.ThreeRead.Results

/-! # Lifting the graph on a clean collection of private blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

theorem approximate : Approximate := by
  intro I Y _ _ E _ p D n h k valid e L W fit cap dist graph
  let σ := (Fintype.equivFin (Ports I Y)).symm
  obtain ⟨bound,⟨m,a,z,close⟩,_⟩ := start valid σ L W fit cap dist graph
  obtain ⟨t,A,ok⟩ := ThreeRead.obtainAnswer a z _ bound close
  exact ⟨_,finish valid σ e L A fit ok⟩

end GroupOptimization.GeneralDeltaIP.PortMap
