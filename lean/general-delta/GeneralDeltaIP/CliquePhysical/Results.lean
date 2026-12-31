import GeneralDeltaIP.CliquePhysical.Realize
import GeneralDeltaIP.CliquePoleWires.Results
import GeneralDeltaIP.CliqueReleasePoles.Results
import GeneralDeltaIP.CliqueMakeSeam.Results
import GeneralDeltaIP.CliqueExternal.Results

/-! # Physical realization of the terminal clique and the exterior equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem physicalPoles : PhysicalPoles := by
  intro E M _ _ k m X t f g R Y D I S F j₀ r₀ L₀ vis lay large U dualEq
  obtain ⟨P,q,h⟩ := Physical.realize vis lay large dualEq modelWires setPrices releasePoles
  exact ⟨P,_,q,h⟩

theorem makeSeam : MakeSeam := makeSeam_of_external externalRead

end GroupOptimization.GeneralDeltaIP.Clique
