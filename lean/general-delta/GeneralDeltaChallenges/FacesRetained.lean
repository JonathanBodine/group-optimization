import GeneralDeltaChallenges.FacesStitch
import GeneralDeltaChallenges.TorsoPatch

/-! # Dual incidence on the retained graph and its multigraph realizations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

open Torso Scenery

def Copy : Prop :=
  ∀ {E V I : Type} {n : ℕ} (a b : E → V) (H : Set E) (l r : I → V) (L : Set I)
    (Z : Set V) (p : Fin n → V),
    Fit a b H Z p → vertices l r L ⊆ Z → Agrees l r L Z a b H → Fit l r L Z p

def Realize : Prop :=
  ∀ {E V : Type} [Fintype V] {G : Scene E V} {o : V} {h : ℕ}
    {W : Drawing G.a G.b (ordinary G o) h} {p : Fin 4 → V} {Z : Set V},
    CompassData G o h W p → Core G o p Z →
    let H := roads G.a G.b (ordinary G o) {o}ᶜ Z
    Disk Prod.fst Prod.snd H p ∧
      ∀ {I : Type} [Fintype I] (l r : I → V) (L : Set I),
        vertices l r L ⊆ Z → Agrees l r L Z Prod.fst Prod.snd H → Disk l r L p

end GroupOptimization.GeneralDeltaIP.Faces
