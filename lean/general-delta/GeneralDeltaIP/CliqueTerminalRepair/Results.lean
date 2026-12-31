import GeneralDeltaIP.CliqueRepairSample.Results
import GeneralDeltaIP.CliqueRestoreTerminals.Results

/-! # Repair an independent sample and restore every terminal -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem terminalRepair : TerminalRepair := by
  intro D b repairAt E M _ _ U B q cap pot large
  obtain ⟨H,sub,loss,one,a,p,sample,pairs⟩ :=
    repairSample D b repairAt U B q cap pot large
  refine ⟨H,sub,loss,one,restoreTerminals H a p sample pairs ?_⟩
  intro i j ne
  exact ⟨q ⟨(i,j),ne⟩,fun x hx ↦ pot.edges x (sub hx) _⟩

end GroupOptimization.GeneralDeltaIP.Clique
