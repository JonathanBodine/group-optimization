import Challenges.DeltaModularIP.Shared.Matroids
import Challenges.DeltaModularIP.Shared.ReadoutBounds
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors
import GroupOptimization.DeltaModularIP.Shared.Relations.GroupExposure

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

section ReadoutParity

open GraphicReadouts (outputs weight t h₀)

variable {O : Type} [Fintype O]

def graphicReadout_aux_parity (O : Type) [Fintype O] :
    (O → ZMod 2) →ₗ[ZMod 2] (O ⊕ Unit → ZMod 2) :=
  LinearMap.pi (Sum.elim (fun i ↦ LinearMap.proj i) (fun _ ↦ Relations.Parity.total O))

def graphicReadout_aux_add (E O : Type) [Fintype O] :
    (E ⊕ O → ZMod 2) →ₗ[ZMod 2] (E ⊕ (O ⊕ Unit) → ZMod 2) :=
  LinearMap.pi (Sum.elim (fun i ↦ LinearMap.proj (.inl i))
    (fun i ↦ (LinearMap.proj i).comp ((graphicReadout_aux_parity O).comp (outputs E O))))

end ReadoutParity
end GroupOptimization.DeltaModularIP
end
