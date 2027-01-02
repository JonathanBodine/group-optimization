import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.CellRoute
import GroupOptimization.DeltaModularIP.Shared.Terminal.Align

/-! # Large opposite shores force every triangle cell to be small -/


/-! # Distance to regularity from a pair join on two large shores -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Finset Matrix Module Binary Function Clique Relations
open scoped Classical

theorem refineJoin :
    ∀ {E : Type} [Fintype E] (J : Space E) (S : Set E), Join J S →
      ∃ (C V : Type) (_ : Fintype C) (_ : Fintype V) (tag : E → C)
        (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits V),
        Refines tag (shore S) ∧ J = A ⊓ LinearMap.ker f ∧ Cells A tag f := by
  intro E _ J S join
  obtain ⟨M,iM,A,f,big,ind,map,eq⟩ := presentJoin J S join
  obtain ⟨C,V,iC,iV,tag,B,h,refines,same,cells⟩ := Clique.triangle (shore S) A f big ind map
  exact ⟨C,V,iC,iV,tag,B,h,refines,eq.trans same,cells⟩

end GroupOptimization.DeltaModularIP.Shared.Pair

end
