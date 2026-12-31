import GeneralDeltaIP.MosaicNine.Results
import GeneralDeltaIP.MosaicFour.Results
import GeneralDeltaIP.MosaicGraphicMinor.Results
import GeneralDeltaIP.MosaicDegree.Results
import GeneralDeltaIP.GridOpp.Dual

/-! # Ruling out a circulation representation in the presence of a cone -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

theorem excludeNine : ExcludeNine := by
  intro graph
  have rank : finrank (ZMod 2) nine ≤ 5 := by
    have r := across.finrank_range_add_finrank_ker
    rw [finrank_pi,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at r
    unfold nine
    omega
  have size : Fintype.card Nine = 9 := by simp [Nine]
  have eq : finrank (ZMod 2) nine + finrank (ZMod 2) (dual nine) = 9 :=
    (finrank_add_finrank_dual nine).trans size
  have ge : 4 ≤ finrank (ZMod 2) (dual nine) := by omega
  have bound : 4 * (finrank (ZMod 2) (dual nine) + 1) ≤ 2 * 9 :=
    (degreeBound _ 4 graph (lt_of_lt_of_le (by decide : 0 < 4) ge) fourWeight).trans_eq
      (congrArg (2 * ·) size)
  omega

theorem forceCone : ForceCone := by
  intro E _ U n many minor graph
  exact excludeNine (graphicMinor _ _ graph (minor.trans (nineMinor n many)).dual)

end GroupOptimization.GeneralDeltaIP.Mosaic
