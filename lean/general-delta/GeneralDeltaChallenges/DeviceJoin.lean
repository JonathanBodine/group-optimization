import GeneralDeltaChallenges.DeviceRestore
import GeneralDeltaChallenges.PairRefine

/-! # Pair joins with bounded regular distance inside each cell -/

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

def CellTest : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (t : E → C)
    (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Pair.Cells Y t f → ThinTest (Y ⊓ LinearMap.ker f) t 6

def JoinTest : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E) (a : ℕ),
    Pair.Join U S →
      (∀ A : Set E, cutOrder U A ≤ 2 → (A ⊆ S ∨ A ⊆ Sᶜ) →
        regularDistance (project U A) ≤ a) →
    InternalTest U (a+6)

end GroupOptimization.GeneralDeltaIP.Device
