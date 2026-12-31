import GeneralDeltaChallenges.TerminalFan
import GeneralDeltaIP.TerminalBranch.Weak
import GeneralDeltaIP.TerminalLift.Weak
import GeneralDeltaIP.TerminalNear.Results
import GeneralDeltaIP.TerminalDelete.Results

/-! # Reducing the small-side induction step to the crossing case

A failed deletion produces a rank-four shore and hence a fan. Projecting
one spoke gives a weakly connected configuration one rank lower. When the
projected spokes have a common end, splitting that end restores the fan.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

theorem crossStep_of_fan (choose : ChooseFan) (casesFan : FanOrCross) : CrossStep := by
  intro draw K _ _ _ M _ S Q t pub tr strong dis large ih short stuck
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · apply nearBase ∅ Q t pub tr strong
    rw [whole,lin,Submodule.span_empty,sup_bot_eq]
    exact Nat.le_succ _
  obtain ⟨X,Y,B,split⟩ := deleteSplit S Q x strong pub.lower large hx (stuck x hx)
  have spokes := smallCut S X Y Q B t pub tr strong split (short X Y B split)
  let H := whole Y Q
  obtain ⟨e,p,fan⟩ := choose S Q H spokes
  have pv := fan.pivot
  have span := projectSpan S Q H e p pv
  have cap : rk (whole (drop S e p) Q) ≤ rk (whole S Q) - 1 := by
    rw [span,pv.hyper,Nat.add_sub_cancel]
  have weak := (pivotWeak S Q H e p t pub tr strong short pv).1
  obtain ⟨V,inst,h,inj,acts,edges⟩ := weakDraw _ ih _ Q t cap pub
    (pivotTraces S Q H e p t pv tr) weak
  have sk : Sketch (drop S e p) Q t h := ⟨inj,acts,edges⟩
  rcases casesFan S Q H e p t h fan sk with center|⟨a,b,c,crossing⟩
  · rw [span] at inj
    refine branch S Q H e t h pv.toHyper pv.mem inj acts ?_ center
    intro y hy inside
    exact edges y ⟨y,⟨hy,fun eq ↦ pv.mem.2 ((show y = e from eq) ▸ inside)⟩,pv.fixes y inside⟩
  exact draw S Q H e p t h pub tr strong dis large ih short fan sk a b c crossing

end GroupOptimization.GeneralDeltaIP.Terminal
