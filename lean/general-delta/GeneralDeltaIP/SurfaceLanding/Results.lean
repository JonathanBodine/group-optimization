import GeneralDeltaIP.SurfaceLand.Results
import GeneralDeltaIP.SurfaceOrder.Results
import GeneralDeltaIP.SurfacePull.Results

/-! # An ordered boundary on the separator itself -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem minor : Minor := minorOf forest

theorem land : Land := landOf pull minor

theorem arrive : Arrive := by
  intro E V _ m l a b H p D K L inj sub dis size fan
  obtain ⟨T,u,cut,inside⟩ := trim inj fan
  obtain ⟨e,order⟩ := enumerate cut size
  exact ⟨_,land inj sub dis cut (fun i ↦ (inside i).2) e order⟩

end GroupOptimization.GeneralDeltaIP.Surface
