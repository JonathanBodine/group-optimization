import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.LayersAndPackingHelpers
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Shared.Binary Shared.Block Shared.Prune

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]

theorem wallsFromGrids_aux_select {B : Type} [Fintype B] [Nonempty B] {n m : ℕ} (f : Fin n → B)
    (size : Fintype.card B * m ≤ n) :
    ∃ r : Fin m ↪o Fin n, ∃ b : B, ∀ i, f (r i) = b := by
  obtain ⟨b,r,hr⟩ := layersAndPacking_aux_select (m := m) Finset.univ f (by simpa using size)
  exact ⟨r,b,fun i ↦ (hr i).2⟩

end
end GroupOptimization.DeltaModularIP
end
