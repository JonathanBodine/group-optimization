import GeneralDeltaIP.MosaicTangle.Results
import GeneralDeltaIP.MosaicSpokes.Results
import GeneralDeltaIP.FocusCells.Results

/-! # A bounded number of marked edges in each cell of either polarity -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

theorem toCells [Fintype E] (r : Regular U) {f : Edge n → E} (many : 100 ≤ n)
    (inj : Injective f) (off : ∀ i, f i ∉ P) (eq : pinRead U P f = gradient n) :
    ∃ (C : Type) (_ : Fintype C) (p : E → C),
      (Focus.Model U p ∨ Focus.Model (dual U) p) ∧
      ∀ c, cutOrder U (fiber p c) ≤ 2 ∧ (fiber (p ∘ f) c).ncard ≤ 1600 := by
  rcases Focus.regularCells U _ r (gridTangle U P n f many inj off eq) with
      ⟨C,_,p,part,model⟩|⟨C,_,p,part,model⟩
  · exact ⟨C,inferInstance,p,.inl model,part⟩
  exact ⟨C,inferInstance,p,.inr model,fun c ↦ ⟨by rw [← cutOrder_dual]; exact (part c).1,
    (part c).2⟩⟩

theorem boundedGrids : BoundedGrids := by
  intro E _ U n many reg
  constructor
  · intro minor
    obtain ⟨P,f,inj,off,eq⟩ := (readMinor _ _).mp minor
    obtain ⟨C,_,p,model,part⟩ := toCells reg many inj off eq
    exact ⟨P,f,C,inferInstance,p,inj,off,eq,model,fun c ↦ (part c).2.trans (by decide)⟩
  intro minor
  obtain ⟨P,f,inj,off,eq⟩ := (readMinor _ _).mp minor
  obtain ⟨C,_,p,model,part⟩ := toCells reg many (inj.comp Sum.inl_injective)
    (fun i ↦ off _) (ordinary eq)
  refine ⟨P,f,C,inferInstance,p,inj,off,eq,model,?_⟩
  intro c
  have order := (readOrder U P f inj off (fiber p c)).trans (part c).1
  rw [eq] at order
  have count := spokeBound n (fiber (p ∘ f) c) order
  have bound : (Sum.inl ⁻¹' fiber (p ∘ f) c).ncard ≤ 1600 := (part c).2
  omega

end GroupOptimization.GeneralDeltaIP.Mosaic
