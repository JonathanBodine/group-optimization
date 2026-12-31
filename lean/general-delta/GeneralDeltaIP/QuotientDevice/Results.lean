import GeneralDeltaIP.QuotientDeviceLocal.Results
import GeneralDeltaIP.QuotientDeviceFull.Results
import GeneralDeltaIP.QuotientDeviceSections.Results

/-! # A two-input relation for every partition into blocks of order at most two -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

theorem realization : Realization := by
  intro E C _ _ U t small
  choose a fits using fun c ↦ localTwo U (fiber t c) (small c)
  exact ⟨relation U t a,full U t a,sections U t a,image U t a fits⟩

end GroupOptimization.GeneralDeltaIP.QuotientDevice
