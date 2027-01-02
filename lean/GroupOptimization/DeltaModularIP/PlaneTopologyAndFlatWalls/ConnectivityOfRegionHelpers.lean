import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.PlaneLocalStructureHelpers
import GroupOptimization.DeltaModularIP.Shared.QuotientDevice.QuotientRank
import GroupOptimization.DeltaModularIP.Shared.Clique.SeamRelation

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

open Shared.Clique.Pasting (dot_eq dot_cut)
open Shared.QuotientDevice (block_iff)

variable {p b α : ℕ} {A : Central p b α} {D : Set A.R}

def connectivityOfRegion_aux_owned (A : Central p b α) (W : Set Point) :=
  ⋃ u ∈ W, A.Hc.owns u

end
end GroupOptimization.DeltaModularIP
end
