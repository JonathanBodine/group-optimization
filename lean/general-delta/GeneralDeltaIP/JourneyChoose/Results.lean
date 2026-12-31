import GeneralDeltaIP.JourneyStart.Results
import GeneralDeltaIP.JourneyFinish.Results
import GeneralDeltaIP.JourneyPermute.Results
import GeneralDeltaIP.JourneyPrices.Results
import GeneralDeltaIP.JourneyTimed.Results

/-! # Choosing a family with integer heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem reroute : Reroute := rerouteOf permute price keepPrice

theorem choose : Choose := by
  intro E V _ d a b p Y H paths
  obtain ⟨L,start,finish⟩ := toLinkage a b p Y paths
  obtain ⟨Q,u,v,left,right,times⟩ := reroute (graph a b) L.starts L.ends H L rfl rfl
  rw [← left,← right] at times
  obtain ⟨B,hB⟩ := ofLinkage a b p Y Q H u v (by rwa [left]) (by rwa [right]) times
  exact ⟨B,u,v,hB⟩

end GroupOptimization.GeneralDeltaIP.Journey
