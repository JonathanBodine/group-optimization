import GeneralDeltaIP.GridTransfer.Basic
import GeneralDeltaIP.GridPack.Results
import GeneralDeltaIP.GridGood.Results

/-! # A larger grid on one space forces a smaller grid on nearby spaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem preserveGrid : PreserveGrid := by
  intro E _ U V n r d h
  obtain ⟨f,hf,eq⟩ := packing n r (by omega)
  have m := h.read_inj hf
  rw [eq] at m
  obtain ⟨Y,hm,b⟩ := transferMinor U V _ m
  exact hm.trans (goodBlock _ _ Y (by omega))

end GroupOptimization.GeneralDeltaIP.Grid
