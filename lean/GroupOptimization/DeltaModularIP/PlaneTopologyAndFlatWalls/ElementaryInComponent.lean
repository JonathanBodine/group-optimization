import Challenges.DeltaModularIP.Shared.Disks
import GraphMinor.Compute.SpecsCrossingReductionProved
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.Clique.Clean
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Order.Ideal
import Mathlib.Topology.Compactness.Lindelof

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

/-- Appendix D.7 (F2), Elementary vectors. The support of an elementary
vector is contained in a single component. -/
theorem elementaryInComponent {E : Type} [Fintype E] (V : BinarySpace E)
    (x : E → ZMod 2) (hx : Elementary V x) :
    ∃ Y, Component V Y ∧ support x ⊆ Y := by
  obtain ⟨tag, split, comp⟩ := Shared.Clique.splitComponents V
  obtain ⟨c, sub⟩ := Shared.Pair.Elementary.one_cell (tag := tag) hx split
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx.2.1
  have eq : tag i = c := sub hi
  subst c
  exact ⟨_, comp i, sub⟩

end GroupOptimization.DeltaModularIP
end
