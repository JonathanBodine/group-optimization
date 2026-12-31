import GeneralDeltaIP.GridFewest.Basic
import GeneralDeltaIP.GridSplit.Results
import GeneralDeltaIP.GridShort.Results
import GeneralDeltaIP.GridLinks.Results
import GeneralDeltaIP.GridLift.Results
import GeneralDeltaIP.GridBound.Results

/-! # Replacing a terminal-free shore in a smallest excluded-minor witness -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Replication

variable {K I E F : Type} [Field K] [Fintype E] [Fintype F]
    {U : Submodule K (E → K)} {V : Submodule K (I → K)} {T S : Set E}

theorem Fewest.exchange {X X' Y Z : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
    {A : Trace.Side K X Z} {A' : Trace.Side K X' Z} {B : Trace.Side K Y Z}
    {R : Set Y} (h : Fewest V (Trace.glue A B) (Sum.inr '' R))
    (cuts : cutData A' = cutData A) (reads : minorData I A' = minorData I A) :
    Nat.card X ≤ Nat.card X' := by
  have excluded : ¬ HasMinor (Trace.glue A' B) V := by
    intro m
    apply h.omitted
    exact liftMinor A A' B V (fun H ↦ (congrFun reads H).subset) m
  have count : Nat.card ↥((Sum.inr : Y → X' ⊕ Y) '' R) =
      Nat.card ↥((Sum.inr : Y → X ⊕ Y) '' R) := by
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
  have small := h.least _ _ excluded count (liftLinks A A' B R cuts.subset h.linked)
  simpa only [Nat.card_sum,add_le_add_iff_right] using small

theorem terminalFree : TerminalFree := by
  intro K I _ _ _ V q
  obtain ⟨b,short⟩ := shortSide (K := K) (I := I) q
  refine ⟨b,?_⟩
  intro E _ U T S h no ord
  let e := Equiv.Set.sumCompl S
  let R : Set ↥(Sᶜ : Set E) := Subtype.val ⁻¹' T
  have sides : e ⁻¹' S = Set.range Sum.inl := by
    ext z
    cases z with
    | inl i => exact iff_of_true i.property ⟨i,rfl⟩
    | inr i =>
      exact iff_of_false i.property (by rintro ⟨_,eq⟩; contradiction)
  have marks : e ⁻¹' T = Sum.inr '' R := by
    ext z
    cases z with
    | inl i =>
      exact iff_of_false (Set.disjoint_left.mp no i.property) (by rintro ⟨_,_,eq⟩; contradiction)
    | inr i =>
      exact ⟨fun hi ↦ ⟨i,hi,rfl⟩,by rintro ⟨j,hj,eq⟩; cases eq; exact hj⟩
  have order := (cutOrder_equiv e U S).trans ord
  rw [sides] at order
  obtain ⟨A,B,eq⟩ := boundarySplit _ q order
  have hh := h.relabel e
  rw [eq,marks] at hh
  obtain ⟨X',iX',A',small,cuts,reads⟩ := short A
  exact (hh.exchange cuts reads).trans small

theorem fewestControlled : FewestControlled := fewestControlled_of_terminalFree terminalFree

end GroupOptimization.GeneralDeltaIP.Grid
