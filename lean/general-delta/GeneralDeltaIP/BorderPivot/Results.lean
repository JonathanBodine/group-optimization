import GeneralDeltaIP.BorderPivot.Basic
import GeneralDeltaIP.BorderFrame.Results
import GeneralDeltaIP.BorderRemove.Results
import GeneralDeltaIP.BorderRestore.Results
import GeneralDeltaIP.BorderEnter.Results
import GeneralDeltaIP.LinearWidth.Results

/-! # Bounding the width of a uniquely labelled minor by the chart theorem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

theorem presentValid : PresentValid := presentValid_of_exchange enter cancel

theorem chartWidth : ChartWidth := by
  intro I _ U A D B v frame
  obtain ⟨p,eq⟩ := removeBorder U A D B v frame
  rw [eq,linearWidth_equiv]
  exact restoreWidth U A B frame.terminals

theorem uniqueFromChart : UniqueFromChart := by
  intro charts h pos
  obtain ⟨w,bound⟩ := charts h (by omega)
  refine ⟨w+2*h,?_⟩
  intro I _ U A D _ small unique
  obtain ⟨B,v,frame⟩ := findFrame U A D unique
  have side : Fintype.card A ≤ h := by simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using small
  have other : Fintype.card B ≤ h := by
    simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using (Set.ncard_le_ncard frame.terminals).trans small
  exact (chartWidth U A D B v frame).trans (Nat.add_le_add
    (bound _ side other (presentValid U A D B v unique frame)) (Nat.mul_le_mul_left _ small))

end GroupOptimization.GeneralDeltaIP.Border
