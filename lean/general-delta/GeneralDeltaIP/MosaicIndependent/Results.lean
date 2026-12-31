import GeneralDeltaIP.MosaicIndependent.Bound
import GeneralDeltaIP.MosaicFree.Results
import GeneralDeltaIP.MosaicSubdivide.Results
import GeneralDeltaIP.MosaicLocal.Results
import GeneralDeltaIP.MosaicIncidence.Results

/-! # Series extensions recover arbitrary independent cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

theorem incidence [Fintype E] [Fintype C] (h : Clear U p) (model : Focus.Model U p) :
    Incidence U := by
  induction hn : Fintype.card E using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases simple : ∀ i, ¬ Repeat U p i
    · exact localGraph U p model (after_simplifying h model simple)
    push Not at simple
    obtain ⟨i,rep⟩ := simple
    have lt : Fintype.card ↥({i}ᶜ : Set E) < n :=
      hn ▸ Fintype.card_subtype_lt (x := i) (by simp)
    apply subdivide U i (rep.imp_right (fun ⟨j,ne,_,eq⟩ ↦ ⟨j,ne,eq⟩))
    exact ih _ lt (h.shrink rep) (keep model _) rfl

theorem independentCells : IndependentCells :=
  fun _ _ model free ↦ incidence (of_free free) model

theorem graphicMarks : GraphicMarks := by
  intro E I C _ _ _ U X p live marks cells
  obtain ⟨S,free,minor⟩ := freeMarks U X p live marks
  refine ⟨S,minor,?_⟩
  rcases cells with pos | neg
  · exact .inr (graphOfIncidence _ (fullCells _ _ (keep pos S) free))
  have model := (projectCells _ _ neg S).2
  rw [← dual_project] at model
  have opp := graphOfIncidence _ (independentCells _ _ model (by rwa [dual_dual]))
  rw [dual_dual] at opp
  exact .inl opp

end GroupOptimization.GeneralDeltaIP.Mosaic
