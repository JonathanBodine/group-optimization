import GeneralDeltaIP.GridWindow.Alternate
import GeneralDeltaIP.GridPalette.Results
import GeneralDeltaIP.GridSlots.Results

/-! # Selecting separated strands and their preceding gaps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem chooseWindow : ChooseWindow := by
  intro t l hl
  obtain ⟨m,uniform⟩ := samePalette t (2*l+1)
  obtain ⟨k,spaced⟩ := broadSlots t m
  refine ⟨k,?_⟩
  intro E _ U X Y P f z h many
  have onP : ⋃₀ P ⊆ (X ∪ Y)ᶜ := fun _ hx ↦ Set.disjoint_left.mp h.off.symm hx
  obtain ⟨g,slots⟩ := spaced P f h.bundle.toPieces (h.inj.mono onP) h.slots many
  obtain ⟨u,Z,consec,colors⟩ := uniform P (ordinary X Y P) f z g slots
  obtain ⟨Q,W,σ,size,win⟩ := Selection.build_window f hl h.bundle.toPieces consec colors
  exact ⟨Q,W,Z,σ,size,win⟩

end GroupOptimization.GeneralDeltaIP.Grid
