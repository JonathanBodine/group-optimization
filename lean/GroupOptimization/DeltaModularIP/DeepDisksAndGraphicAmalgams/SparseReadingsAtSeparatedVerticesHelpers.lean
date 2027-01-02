import Challenges.DeltaModularIP.Shared.BoundarySystems
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors
import GroupOptimization.DeltaModularIP.Shared.ProgramBounds
import Mathlib.Order.Interval.Set.Nat

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

open PlaneWall (Sphere)

section

open Shared.Binary

-- Read potentials along the star of 0, with signs from the orientation.
def sparseReadingsAtSeparatedVertices_aux_root (K : Type) [Field K] (rev : CliqueEdge (n+1) → Bool) :
    (CliqueEdge (n+1) → K) →ₗ[K] (Fin (n+1) → K) :=
  LinearMap.pi fun v ↦ if h : 0 < v then
    let e : CliqueEdge (n+1) := ⟨(0,v),h⟩
    if rev e then -LinearMap.proj e else LinearMap.proj e
    else 0

end
end GroupOptimization.DeltaModularIP.Disk
end
