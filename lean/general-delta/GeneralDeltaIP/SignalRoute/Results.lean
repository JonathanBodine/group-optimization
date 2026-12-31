import GeneralDeltaIP.SignalRoute.Basic
import GeneralDeltaIP.SignalPack.Basic

/-! # Routing retained values in their existing order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem slide : Slide := slide_of_copy copy identity combine

theorem pack : Pack := pack_of_slide slide identity combine

theorem route : Route := route_of_pack pack

end GroupOptimization.GeneralDeltaIP.Signal
