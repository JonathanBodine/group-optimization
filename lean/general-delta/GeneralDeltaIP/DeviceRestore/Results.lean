import GeneralDeltaIP.DeviceRestore.Small
import GeneralDeltaIP.DeviceRestore.Internal
import GeneralDeltaIP.DeviceCut.Results
import GeneralDeltaIP.CellRoute.Results

/-! # Restoration through one simultaneous compression -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem restore : Restore := by
  intro k h a
  obtain ⟨b,test⟩ := GroupOptimization.GeneralDeltaIP.Flag.internalBound k (max (a+5) (4*h))
  refine ⟨b,?_⟩
  intro E M C _ _ _ t s Y f fr U hu flags packed blocks
  apply test U flags
  apply internal U t a (4*h) (deviceCut t s Y f fr U hu) blocks
  intro I _ P l _ _ four thin
  exact (smallSurvival t s Y f fr U hu P l four thin).trans (Nat.mul_le_mul_left _ packed)

end GroupOptimization.GeneralDeltaIP.Device
