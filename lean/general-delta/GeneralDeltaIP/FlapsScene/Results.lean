import GeneralDeltaIP.FlapsExtend.Results
import GeneralDeltaIP.FlapsRealize.Results
import GeneralDeltaIP.FlapsAlign.Results

/-! # Simultaneous replacement with an arbitrary exterior -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem compress : Compress := by
  intro E C V M _ _ _ _ G S D A s l r placed joined complete
  obtain ⟨F,f⟩ := realize G S l r
  obtain ⟨left,right⟩ := matchReadings G S D A s l r F placed complete f
  exact ⟨F,f,partialReplacement S D s l r joined complete _ _ left right⟩

end GroupOptimization.GeneralDeltaIP.Flaps
