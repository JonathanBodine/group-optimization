import GeneralDeltaChallenges.DeviceMinor

/-! # Restoring the distance bound through a compression -/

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

def ThinTest [Fintype E] (U : Space E) (t : E → C) (b : ℕ) :=
  ∀ {I : Type} [Fintype I] (P : Set E) (l : I → E), Injective l →
    Disjoint P (Set.range l) → InternalFour (survive U P l) →
    (∀ c, ((t ∘ l) ⁻¹' {c}).ncard ≤ 3) → regularDistance (survive U P l) ≤ b

def Internal : Prop :=
  ∀ {E C : Type} [Fintype E] (U : Space E) (t : E → C) (a b : ℕ),
    (∀ c, cutOrder U (t ⁻¹' {c}) ≤ 2) →
    (∀ c, regularDistance (project U (t ⁻¹' {c})) ≤ a) →
    ThinTest U t b → InternalTest U (max (a+5) b)

def Restore : Prop :=
  ∀ k h a : ℕ, ∃ b : ℕ, ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ U, Realizes Y f U → nonregularity U ≤ k →
    regularDistance (U.map f) ≤ h →
    (∀ c, regularDistance (project U (t ⁻¹' {c})) ≤ a) → regularDistance U ≤ b

end GroupOptimization.GeneralDeltaIP.Device
