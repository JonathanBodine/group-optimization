import GeneralDeltaIP.CarveRim.Results
import GeneralDeltaIP.TiersLayers.Results
import GeneralDeltaIP.TiersAssign.Results
import GeneralDeltaIP.TiersWidth.Results

/-! # A cut with two grid witnesses and a nested disk presentation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tiers

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces Carve Scenery

variable {E V F I J : Type} {m n k l h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {A B Z : Set V} {f : V → ℕ}

theorem install : Install := by
  intro E V F _ _ _ m l N k G K p c d q R A same aeq beq sub rim' inj wit stack size inn out
  obtain ⟨n,y,e,t,eq,pg⟩ := stack.pages (l+1) (by omega) le_rfl
  let S := inside c d K.graph t e
  have sp : split K.a K.b K.graph S (A (l+1)) (R (l+1)) := by
    rw [← eq]
    exact (divide pg).1
  obtain ⟨f,hf⟩ := assign stack.chain
  obtain ⟨deep,low⟩ := layers wit inj stack hf eq pg (N+1) (by omega) (by omega)
  refine ⟨S,?_,V,inferInstance,m,n,N+1,l,K,y,p,(closed y (A (l+1)))ᶜ,f,
    same.symm,border pg rim',order wit pg.row pg.col pg.sep 1,⟨rim',low,deep⟩,by omega,by omega⟩
  rw [aeq,beq] at sp inn out
  exact width sub sp inn out

end GroupOptimization.GeneralDeltaIP.Tiers
