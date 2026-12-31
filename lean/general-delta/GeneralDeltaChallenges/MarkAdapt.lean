import GeneralDeltaChallenges.MarkCompare
import GeneralDeltaChallenges.WingPorts

/-! # Boundary readings adapted to a chosen representative triple -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type}

def Adapts (B : Submodule (ZMod 2) (ι → ZMod 2)) (D I : Set ι)
    (e : Fin 3 → ι) (g : Ports ι) : Prop :=
  Boundary B D g ∧ Local D g ∧ ∀ x ∈ center B I, ∀ j, g j x = x (e j)

def Adapt : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (I : Set ι) (c : C) (e : Fin 3 → ι),
    Pivots B p I → ReadsAll (center B I) (fiber p c) e →
      ∃ g, Adapts B (fiber p c) I e g

end GroupOptimization.GeneralDeltaIP.Mark
