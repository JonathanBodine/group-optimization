import GeneralDeltaChallenges.WallGraphMap

/-! # Choosing distinct graph edges for a subdivision -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

def SimpleSteps : Prop :=
  ∀ {E H : Type} (l r : E → H) (d : E → ℕ),
    BoxGrid.Distinct l r → BoxGrid.Distinct (source l d) (target r d)

def Edges : Prop :=
  ∀ {M V E H : Type} (a b : M → V) (X : Set M) (l r : E → H) (d : E → ℕ)
    (p : Nodes H d → V), BoxGrid.Distinct l r → Injective p →
    (∀ i, Adj a b X (p (source l d i)) (p (target r d i))) →
      Nonempty (Mapping a b X l r)

def SimpleWall : Prop :=
  ∀ s, BoxGrid.Distinct (lo s) (hi s) ∧ ThinGraph (lo s) (hi s)

end GroupOptimization.GeneralDeltaIP.WallGraph
