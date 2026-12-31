import GeneralDeltaIP.TerminalThin.Results
import GeneralDeltaIP.TerminalPick.Results
import GeneralDeltaIP.TerminalPairs.Results
import GeneralDeltaIP.TerminalCells.Results
import GeneralDeltaIP.Binary.Duality

/-! # Triangle cells from the modular clique core -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem coordinates {E : Type} [Fintype E] (W : Space E) :
    ∃ (R : Type) (_ : Fintype R) (g : Bits E →ₗ[ZMod 2] Bits R), LinearMap.ker g = W := by
  let g : Bits E →ₗ[ZMod 2] Bits (dual W) :=
    LinearMap.pi fun y ↦ dotProductBilin (ZMod 2) (ZMod 2) y.val
  refine ⟨_,inferInstance,g,?_⟩
  apply Eq.trans _ (dual_dual W)
  ext x
  rw [LinearMap.mem_ker,mem_dual]
  exact ⟨fun h y hy ↦ congrFun h ⟨y,hy⟩,fun h ↦ funext fun y ↦ h y.val y.property⟩

theorem preserve : Preserve := by
  intro core E C M _ _ _ p A f four ind pair
  obtain ⟨R,ir,g,ker⟩ := coordinates (A ⊓ LinearMap.ker f)
  obtain ⟨X,c,stage,least,components⟩ := pick A p g
  have eq : LinearMap.ker (g.comp (load X c)) =
      A.comap (load X c) ⊓ LinearMap.ker (f.comp (load X c)) := by
    rw [LinearMap.ker_comp,ker,Submodule.comap_inf,LinearMap.ker_comp]
  obtain ⟨V,iv,h,render,simple⟩ := core _ _ _ four
    (markerPairs A p g X c f stage components ker pair) eq
    (thinBoundary A p g X c stage least ind)
  obtain ⟨u,same,cells⟩ := markerCells A p g X c f stage h render
    (fun e ↦ by convert simple e using 3)
  exact ⟨E,V,inferInstance,iv,c,X,u,stage.refines,same,cells⟩

theorem decompose : Decompose := by
  intro core E C M _ _ _ tag A f four ind pair
  obtain ⟨J,V,ij,iv,c,X,u,ref,render,cells⟩ := preserve core tag A f four ind pair
  refine ⟨J,M ⊕ V,ij,inferInstance,c,X,u,ref,?_,cells⟩
  ext x
  simpa only [Submodule.mem_inf,LinearMap.mem_ker,map_zero] using (render x 0).symm

end GroupOptimization.GeneralDeltaIP.Terminal
