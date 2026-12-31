import GeneralDeltaIP.CliqueSeam.Results
import GeneralDeltaIP.CliqueSeamRelation.Results

/-! # The repaired parents with fresh exterior potentials -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

theorem pasteRepair : PasteRepair := by
  intro E T V _ _ _ b U I X a c B H p seam sub keyed loss
  obtain ⟨L,eq,top,words,pairs⟩ := seamRelation U I X a c B H p seam sub keyed
  obtain ⟨le,near⟩ := seamCost U _ I X a c B H seam sub loss eq
  obtain ⟨f,map,dual⟩ := freeMap L top pairs
  rw [words] at map dual
  exact ⟨_,f,le,near,dual,map⟩

end GroupOptimization.GeneralDeltaIP.Clique
