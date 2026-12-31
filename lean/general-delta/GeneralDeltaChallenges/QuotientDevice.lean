import GeneralDeltaChallenges.FocusList
import GeneralDeltaChallenges.DeviceFeed

/-! # The quotient of a projection by its supported section as a two-input device -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

abbrev Two := Bits (Fin 2)

def Presents (U : Space E) (S : Set E) (a : Two →ₗ[ZMod 2] Bits S) :=
  ∀ x, x ∈ project U S ↔ ∃ b : Two, x - a b ∈ sectionSpace U S

def Local : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E), cutOrder U S ≤ 2 →
    ∃ a, Presents U S a

def product (U : Space E) (t : E → C) : Space E :=
  ⨅ c : C, (project U (fiber t c)).comap (restrictCoords (ZMod 2) (fiber t c))

abbrev Slots (t : E → C) := ∀ c, Two →ₗ[ZMod 2] Bits (fiber t c)

def pair (E C : Type) (c : C) :=
  (read (ZMod 2) (Prod.mk c)).comp (marks E (C × Fin 2))

def relation (U : Space E) (t : E → C) (a : Slots t) : Relations.Rel E (C × Fin 2) :=
  ⨅ c : C, (sectionSpace U (fiber t c)).comap
    ((restrictCoords (ZMod 2) (fiber t c)).comp (phys E (C × Fin 2)) -
      (a c).comp (pair E C c))

def Full : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (t : E → C) (a : Slots t),
    Inputs t Prod.fst (relation U t a)

def Sections : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (t : E → C) (a : Slots t),
    fiberZero (relation U t a) = pieces U t

def Image : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (t : E → C) (a : Slots t),
    (∀ c, Presents U (fiber t c) (a c)) →
    (relation U t a).map (phys E (C × Fin 2)) = product U t

def Realization : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (t : E → C),
    (∀ c, cutOrder U (fiber t c) ≤ 2) →
    ∃ R : Relations.Rel E (C × Fin 2), Inputs t Prod.fst R ∧
      fiberZero R = pieces U t ∧ R.map (phys E (C × Fin 2)) = product U t

end GroupOptimization.GeneralDeltaIP.QuotientDevice
