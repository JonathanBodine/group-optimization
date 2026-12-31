import GeneralDeltaChallenges.MosaicTangle
import GeneralDeltaChallenges.MosaicCone

/-! # Projections retaining large grids and cones -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

open Triangular

def MarkedReduction : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (U : Space E) (Z : Space M) (X : Space I) (b d : ℕ),
    Bounded U Z b → Live X → HasMinor Z (expansion X d) →
    Fintype.card I * b < d → GraphicProjection U X

def Inside : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (X : Space I) (S : Set E),
    GraphicProjection (project U S) X → GraphicProjection U X

def RegularGrids : Prop :=
  ∀ m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E), Regular U →
    (HasMinor U (gradient n) → GraphicProjection U (gradient m)) ∧
    (HasMinor U (cone n) → GraphicProjection U (cone m))

def Plain : Prop :=
  ∀ k m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E),
    tau U ≤ k → HasMinor U (gradient n) → GraphicProjection U (gradient m)

def Apex : Prop :=
  ∀ k m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E),
    tau U ≤ k → HasMinor U (cone n) →
    ∃ S : Set E, HasMinor (project U S) (cone m) ∧ Clique.Graphical (project U S)

end GroupOptimization.GeneralDeltaIP.Mosaic
