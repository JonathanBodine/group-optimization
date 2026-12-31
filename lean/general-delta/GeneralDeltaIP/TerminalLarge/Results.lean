import GeneralDeltaIP.TerminalLarge.Basic
import GeneralDeltaIP.TerminalGlue.Results
import GeneralDeltaIP.TerminalMax.Results
import GeneralDeltaIP.TerminalRestoreSix.Results
import GeneralDeltaIP.TerminalLift.Weak

/-! # Drawing both sides at smaller rank and restoring the common clique -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem assembleSides : AssembleSides := by
  intro sides connect last join K _ _ _ M _ S Q t pub tr st _ _ ih big
  obtain ⟨X,Y,B,cut⟩ := findMax S Q big
  obtain ⟨N,iN,v,w,d,face,sp,choice,left,trace,lower⟩ :=
    sides S X Y Q B t pub tr st cut.toSplit cut.large ih
  have right := connect S X Y Q B w d pub.lower st cut sp.1 sp.2.1 choice
  obtain ⟨V,iV,h,inj,acts,edges⟩ := ih (Y ∪ five B w d) Q t (by omega) pub trace right
  have sk : Sketch (Y ∪ five B w d) Q t h := ⟨inj,acts,edges⟩
  exact join S X Y Q B t v cut.toSplit face.pub left h (sk.restrict Set.subset_union_left)
    (last S X Y Q B t v w d pub tr cut.toSplit face sp choice right h sk)

theorem largeSide : LargeSide := assembleSides twoSides fiveStrong restoreSix glue

end GroupOptimization.GeneralDeltaIP.Terminal
