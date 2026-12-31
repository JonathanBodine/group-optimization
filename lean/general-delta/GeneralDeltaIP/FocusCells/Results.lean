import GeneralDeltaIP.FocusGraph.Results
import GeneralDeltaIP.FocusContacts.Results
import GeneralDeltaIP.FocusEvaluation.Results
import GeneralDeltaIP.FocusRegroup.Results
import GeneralDeltaIP.FocusWire.Results
import GeneralDeltaIP.FocusContactsWire.Results
import GeneralDeltaIP.FocusLocalize.Results
import GeneralDeltaIP.FocusCore.Results
import GeneralDeltaIP.CellOrder.Cut
import GeneralDeltaIP.MarkClassify.Results

/-! # Cell partitions at a tangle in a regular space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.GeneralDeltaIP.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}
    {V : Type} {G : Mark.Ends M V}

theorem graphModel : GraphModel := graphModel_of_parts evaluation graphContacts

theorem Model.order [Fintype E] (h : Model U p) (c : C) : cutOrder U (fiber p c) ≤ 2 := by
  obtain ⟨V,_,A,g,rfl,cells⟩ := h
  exact Pair.Cells.cutOrder_le cells c

theorem Model.partitions [Fintype E] [Fintype C] (h : Model U p)
    (small : ∀ c, P (fiber p c)) : Partitions U P :=
  ⟨C,inferInstance,p,fun c ↦ ⟨h.order c,small c⟩,h⟩

theorem flowModel : FlowModel := by
  intro E M C V _ _ _ _ U G p q f h shape large four P tan small
  obtain ⟨H,d,stars,eq,size⟩ := regroup G q h.cover shape large four
  have m := merge _ _ _ _ _ h d
  rw [show (fun j ↦ seen q (fiber d j)) = packet G H from funext eq] at m
  obtain ⟨uses,ok⟩ := wireTest G H
  have out := modelOfTest _ _ _ _ _ m _ uses ok (wireContacts G H stars)
  apply out.partitions
  intro j
  exact smallUnion _ _ _ _ _ h P tan small (fiber d j) (by rw [eq]; exact (size _).trans (by decide))

theorem regularCells : RegularCells := by
  intro E _ U P reg tan
  obtain ⟨M,C,_,_,p,q,Z,f,model,small,shape,large,four,r⟩ := core U P reg tan
  obtain ⟨v,G,h|h⟩ := Mark.classify Z r four large
  · subst Z
    exact .inr ((graphModel U G p q f model shape four).partitions small)
  have hz : Z = dual (Mark.tension G) := by rw [← h,dual_dual]
  subst Z
  exact .inl (flowModel U G p q f model shape large four P tan small)

end GroupOptimization.GeneralDeltaIP.Focus
