import Challenges.DeltaModularIP.Shared.Disks
import GraphMinor.Compute.SpecsCrossingReductionProved
import GroupOptimization.DeltaModularIP.Defs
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

section

variable {Y : Type} [Fintype Y] (V : BinarySpace Y)

theorem exposedLinearForms_aux_split (S : Set Y) :
    Splits V S ↔ ∀ x ∈ V, S.indicator x ∈ V := by
  rw [Splits, conn_eq, Shared.Binary.cutOrder_eq_zero_iff]
  constructor
  · intro h x hx
    obtain ⟨y,hy,hy',he⟩ := Shared.Binary.mem_sectionSpace.mp
      (h.symm ▸ (show Shared.Binary.restrictCoords (ZMod 2) S x ∈
        Shared.Binary.project V S from ⟨x,hx,rfl⟩))
    have eq : S.indicator x = y := by
      funext i
      by_cases hi : i ∈ S
      · exact (Set.indicator_of_mem hi _).trans (congrFun he ⟨i,hi⟩).symm
      exact (Set.indicator_of_notMem hi _).trans (congrFun hy' ⟨i,hi⟩).symm
    rwa [eq]
  intro h
  refine le_antisymm (Shared.Binary.sectionSpace_le_project _ _) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact Shared.Binary.mem_sectionSpace.mpr
    ⟨_,h x hx,funext fun i ↦ Set.indicator_of_notMem i.property _,
      funext fun i ↦ Set.indicator_of_mem i.property _⟩

end
end GroupOptimization.DeltaModularIP
end
