import Challenges.DeltaModularIP.Shared.BoundarySystems
import GroupOptimization.DeltaModularIP.Defs
import Mathlib.Analysis.Convex.GaugeRescale

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

section

theorem dualGrid_aux_expand [Fintype I] [DecidableEq I] (x : Bits I) :
    x = ∑ i, x i • (Pi.single i 1 : Bits I) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

end
end GroupOptimization.DeltaModularIP.Disk
end
