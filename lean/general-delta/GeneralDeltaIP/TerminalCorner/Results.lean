import GeneralDeltaIP.TerminalCorner.Blocked
import GeneralDeltaIP.TerminalCorner.Tip
import GeneralDeltaIP.TerminalLast.Results
import GeneralDeltaIP.TerminalSqueeze.Results
import GeneralDeltaIP.TerminalNewTip.Results
import GeneralDeltaIP.TerminalFanStep.Results

/-! # All small sides, including the last terminal split -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem cornerTip : CornerTip := by
  intro K _ _ _ M V _ _ S Q H e p t h pub st clean short fan d a b c cross U Z bound apart
  obtain ⟨X,gr⟩ := enclose S Q H e p t h fan d a b c cross U Z bound
  obtain ⟨full,dim⟩ := squeeze S Q H e p t h X U Z c st short fan d gr apart
  exact from_group pub clean fan d gr apart full dim

theorem crossDraw : CrossDraw := by
  intro K _ _ _ M V _ _ S Q H e p t h pub tr st clean _ ih short fan d a b c cross
  have strong := (pivotWeak S Q H e p t pub tr st short fan.pivot).2
  have blocked := blockCross S Q H e p t h pub tr fan d a b c cross
  obtain ⟨U,Z,bound,apart⟩ := lastEnd S Q H e p t h fan d strong a b c cross blocked
  obtain ⟨m,χ,tip⟩ := cornerTip S Q H e p t h pub st clean short fan d a b c cross U Z bound apart
  exact tipDraw S Q t c m χ pub tr st tip ih

theorem smallSides : SmallSides := crossStep crossDraw

end GroupOptimization.GeneralDeltaIP.Terminal
