import GeneralDeltaChallenges.InterpolationUniform
import GeneralDeltaChallenges.RepairPotential

/-! # Pair generation from laminar parity constraints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

/-- The constant equation enforces even total parity. -/
def parity (U : Space I) [Fintype I] :=
  dual (U ⊔ Submodule.span (ZMod 2) {(1 : Bits I)})

def LaminarProduct : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J),
    laminar f D → multiplicative (rows f D ⊔ Submodule.span (ZMod 2) {(1 : Bits I)})

def LaminarPairs : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
    laminarCost f D k → closePairs (parity (rows f D)) k

def ExtendTest : Prop :=
  ∀ {J : Type} [Fintype J] (W : Space J) (F : Set J),
    ∃ D R v, IdentityRows W D v ∧ R ⊆ D ∧ center W F = rows v R

def ForestPins : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J]
    (W : Space J) (H : Bits J →ₗ[ZMod 2] Bits I) (k : ℕ),
    (∀ D, chart W D → forest W H D k) →
    ∀ F, closePairs (parity ((center W F).map H)) k

end GroupOptimization.GeneralDeltaIP.Interpolation
