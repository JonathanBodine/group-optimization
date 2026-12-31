import GeneralDeltaChallenges.TerminalResult
import GeneralDeltaIP.TerminalLarge.Results
import GeneralDeltaIP.TerminalCorner.Route

/-! # The graphic core and the triangle refinement theorem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem ambient : Ambient := remaining largeSide

theorem graphicCore : GraphicCore := translate ambient

theorem extending : Extending := preserve graphicCore

theorem parentOnly : ParentOnly := route graphicCore

end GroupOptimization.GeneralDeltaIP.Terminal

namespace GroupOptimization.GeneralDeltaIP.Clique

theorem triangle : Triangle := Terminal.decompose Terminal.graphicCore

end GroupOptimization.GeneralDeltaIP.Clique

namespace GroupOptimization.GeneralDeltaIP.Terminal

theorem represent_of_trim (trim : TrimDrawing) : Represent := by
  intro K _ _ _ M _ S Q t pub tr st
  obtain ⟨V,iV,h,inj,acts,simple⟩ := ambient S Q t pub tr st
  exact trim S Q t h pub st ⟨inj,acts,simple⟩

end GroupOptimization.GeneralDeltaIP.Terminal
