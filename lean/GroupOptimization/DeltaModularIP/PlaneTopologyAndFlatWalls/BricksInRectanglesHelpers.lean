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

variable {h : ℕ} {I : Type}

theorem bricksInRectangles_aux_neighbor (hh : 2 ≤ h) {u : Point} (hu : u ∈ sites h) :
    ∃ l ∈ links h, u ∈ ({l.1,l.2} : Set Point) := by
  rcases u with ⟨x,y⟩
  by_cases hi : x ≤ 2
  · refine ⟨((x,y),(x+1,y)),⟨hu,?_,.inl rfl⟩,by simp⟩
    simp only [sites,Set.mem_ofPred_eq,ne_eq,Prod.mk.injEq] at hu ⊢
    split_ifs at hu ⊢ <;> omega
  · refine ⟨((x-1,y),(x,y)),⟨?_,hu,.inl (Prod.ext (by dsimp; omega) rfl)⟩,by simp⟩
    simp only [sites,Set.mem_ofPred_eq,ne_eq,Prod.mk.injEq] at hu ⊢
    split_ifs at hu ⊢ <;> omega

end
end GroupOptimization.DeltaModularIP
end
