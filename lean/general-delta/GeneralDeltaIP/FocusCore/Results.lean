import GeneralDeltaIP.FocusCombine.Results
import GeneralDeltaIP.FocusSmall.Results
import GeneralDeltaIP.FocusOrder.Results
import GeneralDeltaIP.FocusPort.Results
import GeneralDeltaIP.FocusCenter.Results
import GeneralDeltaIP.FocusCoalesce.Results
import GeneralDeltaIP.BlockOne.Results
import GeneralDeltaIP.WingTwo.Results
import GeneralDeltaIP.WingCost.Basic

/-! # An internally four-connected regular center with all block readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.GeneralDeltaIP.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

theorem viewOrder : ViewOrder := viewOrder_of_parts wholeView
theorem unitOrder : UnitOrder := unitOrder_of_parts wholeView
theorem smallUnion : SmallUnion := smallUnion_of_order viewOrder
theorem many : Many := many_of_order viewOrder
theorem coalesce : Coalesce := coalesce_of_parts merge unitOrder smallUnion many

theorem clear_regular [Fintype E] (reg : Regular U) (D : Set E) :
    Regular (center U D) :=
  regularDistance_eq_zero_iff.mp
    (Nat.eq_zero_of_le_zero ((Wing.center_distance _ D).trans_eq reg.zero))

theorem firstCenter : FirstCenter := by
  intro E _ U P reg t
  obtain ⟨p,D,parts,pins,conn⟩ := orderOne U P (t.lower (by decide))
  obtain ⟨⟨R,hr⟩,_⟩ := simplify_eq U D
  obtain ⟨f,h⟩ := viewCenter U p D R pins hr
  have small (c) := (parts c).2
  have size := many _ _ _ _ _ h P t small
  obtain ⟨a,view,tan⟩ := coalesce _ _ _ _ _ h P t small (fun c ↦
    portSmall _ _ _ hr ((pins.fiber_rank c).trans_le (parts c).1))
  exact ⟨R,inferInstance,a,_,f,view,tan,conn R hr (by rw [Nat.card_eq_fintype_card]; omega),
    (clear_regular reg D).project _⟩

theorem secondCenter : SecondCenter := by
  intro E _ U P reg t three
  obtain ⟨p,D,sys,conn⟩ := Wing.orderTwo U P three (t.lower (by decide))
  obtain ⟨⟨R,hr⟩,_⟩ := simplify_eq U D
  obtain ⟨f,h⟩ := viewCenter U p D R sys.pins hr
  have small (c) := (sys.parts c).2
  have size := many _ _ _ _ _ h P t small
  refine ⟨R,inferInstance,p,_,_,f,h,small,?_,size,
    conn R hr (by rw [Nat.card_eq_fintype_card]; omega),(clear_regular reg D).project _⟩
  intro c
  apply portShape _ _ _ hr ((sys.pins.fiber_rank c).trans_le (sys.parts c).1)
  by_cases large : 2 ≤ Nat.card (fiber p c)
  · exact .inr ((sys.wings c large).2.1)
  left
  refine ((sys.pins.fiber_rank c).trans_le (cutOrder_le_card _ _)).trans ?_
  rw [← Nat.card_eq_fintype_card]
  omega

theorem core : Core := by
  intro E _ U P reg t
  obtain ⟨M,_,a,Z,f,view,tan,conn,r⟩ := firstCenter _ _ reg t
  obtain ⟨I,_,p,q,X,g,h,small,shape,n,four,r'⟩ := secondCenter _ _ r tan conn
  exact ⟨I,M,inferInstance,inferInstance,p ∘ a,q,X,g.comp f,
    combined _ _ _ _ _ _ _ _ view h,small,shape,n,four,r'⟩

end GroupOptimization.GeneralDeltaIP.Focus
