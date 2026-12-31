import GeneralDeltaChallenges.MosaicExpand
import GeneralDeltaChallenges.CellEdges
import GeneralDeltaChallenges.CliqueSpanning

/-! # Edge incidence models on independent cells and their duals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

def Incidence (U : Space E) :=
  ∃ (V : Type) (_ : Fintype V) (g : Bits E →ₗ[ZMod 2] Bits V),
    Pair.EdgeMap g ∧ U = LinearMap.ker g

def Subdivide : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (i : E),
    ((∀ x ∈ U, x i = 0) ∨ ∃ j, i ≠ j ∧ ∀ x ∈ U, x i = x j) →
    Incidence (project U {i}ᶜ) → Incidence U

def GraphOfIncidence : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E), Incidence U → Clique.Graphical (dual U)

def LocalGraph : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (p : E → C),
    Focus.Model U p →
    (∀ c, (fiber p c).ncard ≤ 3 ∧
      (fiber p c).ncard ≤ finrank (ZMod 2) (project U (fiber p c)) + 1) →
    Incidence U

def FullCells : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (p : E → C),
    Focus.Model U p → Free U p → Incidence U

def IndependentCells : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (p : E → C),
    Focus.Model U p → Free (dual U) p → Incidence U

def ProjectCells : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (p : E → C),
    Focus.Model U p → ∀ S, Focus.Model (project U S) (p ∘ Subtype.val) ∧
      Focus.Model (sectionSpace U S) (p ∘ Subtype.val)

def GraphicProjection [Fintype E] (U : Space E) (X : Space I) :=
  ∃ S : Set E, HasMinor (project U S) X ∧
    (Clique.Graphical (project U S) ∨ Clique.Graphical (dual (project U S)))

def GraphicMarks : Prop :=
  ∀ {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
    (U : Space E) (X : Space I) (p : E → C),
    Live X → Marking U X p → (Focus.Model U p ∨ Focus.Model (dual U) p) → GraphicProjection U X

end GroupOptimization.GeneralDeltaIP.Mosaic
