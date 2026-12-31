import GeneralDeltaIP.FocusNear.Results
import GeneralDeltaIP.FocusTestGraph.Results
import GeneralDeltaIP.FocusPieces.Results
import GeneralDeltaIP.Pair.Cells

/-! # Graphic list at a tangle in a space close to regular -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.GeneralDeltaIP.Flag

variable {E M I J C : Type} {U W R : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

theorem Model.graph [Fintype E] [Fintype C] (h : Model (dual W) p) :
    Clique.Graphical (W.map (tests (dual (pieces W p)))) := by
  obtain ⟨V,_,g,eq,cells⟩ := canonicalModel W p h
  have out := testGraph _ _ (Pair.Cells.mapping cells)
  rw [← eq,dual_dual] at out
  exact out

theorem graphicList : GraphicList := by
  intro E _ U R t P reg dist tan
  obtain ⟨W,C,_,p,polarity,rpart,upart,cells⟩ := nearCells U R t P reg dist tan
  exact ⟨W,C,inferInstance,p,polarity,rpart,upart,cells.graph⟩

end GroupOptimization.GeneralDeltaIP.Focus
