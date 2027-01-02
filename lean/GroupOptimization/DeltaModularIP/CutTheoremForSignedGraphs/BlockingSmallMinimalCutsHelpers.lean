import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut
open private GainGraphs.independent_column_selection from GroupOptimization.EP.CharacterCut

section

variable [Fintype J] (D : Network I J)

def blockingSmallMinimalCuts_aux_rim (F : Set I) :=
  Finset.univ.filter fun e ↦ D.tail e ∈ F ∧ D.head e ∉ F

theorem blockingSmallMinimalCuts_aux_cap (F : Set I) :
    D.cap F = ∑ e ∈ blockingSmallMinimalCuts_aux_rim D F, D.capacity e := by
  rw [blockingSmallMinimalCuts_aux_rim,Finset.sum_filter]
  rfl

end
end GroupOptimization.DeltaModularIP.Cut
end
