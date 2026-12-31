import GeneralDeltaIP.JumpDistance.Results
import GeneralDeltaIP.JumpPrefix.Results

/-! # An induced path between two connected roles -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem shortest : Shortest := by
  intro I J w a b connected
  obtain ⟨d,p,q,f,first,last,steps,dist⟩ := distance w a b connected
  exact ⟨d,p,q,first,last,geodesic w p q f steps dist⟩

end GroupOptimization.GeneralDeltaIP.Jump
