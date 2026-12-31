import GeneralDeltaChallenges.MosaicEdges

/-! # A nine-edge obstruction to the wrong polarity of a cone -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

abbrev Nine := Fin 3 × Fin 3

/-- The opposite potential set has one vertex fixed at zero. -/
def across : Bits (Fin 2 ⊕ Fin 3) →ₗ[ZMod 2] Bits Nine :=
  LinearMap.pi fun e ↦ (LinearMap.proj (Sum.inr e.2) : Bits (Fin 2 ⊕ Fin 3) →ₗ[ZMod 2] ZMod 2)
    - Fin.cases 0 (fun i ↦ LinearMap.proj (Sum.inl i)) e.1

def nine : Space Nine := LinearMap.range across

def NineMinor : Prop :=
  ∀ n, 2 ≤ n → HasMinor (cone n) nine

def FourWeight : Prop :=
  ∀ x ∈ dual nine, x ≠ 0 → 4 ≤ (support x).ncard

def DegreeBound : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (k : ℕ),
    Clique.Graphical U → 0 < finrank (ZMod 2) U → (∀ x ∈ U, x ≠ 0 → k ≤ (support x).ncard) →
      k * (finrank (ZMod 2) U + 1) ≤ 2 * Fintype.card E

def GraphicMinor : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (X : Space I),
    Clique.Graphical U → HasMinor U X → Clique.Graphical X

def ExcludeNine : Prop := ¬ Clique.Graphical (dual nine)

def ForceCone : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ),
    2 ≤ n → HasMinor U (cone n) → ¬ Clique.Graphical (dual U)

end GroupOptimization.GeneralDeltaIP.Mosaic
