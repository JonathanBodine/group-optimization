import GeneralDeltaChallenges.CylinderShell

/-! # Coincidences on an inner square -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair SquareTest Exterior Readout LinkedTest
open Grid Interior WallGraph

variable {I J K X Y E M F R C S T W V H : Type}
    {d h k m n p r s t l b : ℕ}

def Span : Prop :=
  ∀ {m : ℕ} {d e : Layer m} (a b : Fin 4) (s t : Layer m), d ≤ d.rev → e ≤ e.rev →
    face d a (clip d s) = face e b (clip e t) → d = e

def Coincide : Prop :=
  ∀ {m : ℕ} {d : Layer m} (a b : Fin 4) (s t : Layer m), d < d.rev →
    face d a (clip d s) = face d b (clip d t) →
    a = b ∨
      (cornerStep a = b ∧ clip d s = d.rev ∧ clip d t = d) ∨
      (cornerStep b = a ∧ clip d s = d ∧ clip d t = d.rev)

def AllSlots : Prop :=
  ∀ {m : ℕ} (x : Tube m), ∃ (a : Fin 4) (t : Layer m), x = place x.1 a t

end GroupOptimization.GeneralDeltaIP.Cylinder
