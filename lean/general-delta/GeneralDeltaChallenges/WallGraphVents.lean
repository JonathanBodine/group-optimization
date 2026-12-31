import GeneralDeltaChallenges.WallGraphTest

/-! # Separated tests and the off-wall parts of their compasses -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def vents (W : Drawing a b X h) (D B : Set V) : Set V :=
  {v | ∃ S ⊆ offWall W D, Tied a b Set.univ S ∧ v ∈ S ∧ ∃ u ∈ B, linkedTo a b S u}

def VentYard : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g) (D : Set V), Grounded R D → Confined W R D →
    yard R D ⊆ Set.range R.nodes ∪ vents W D (Set.range R.nodes)

def VentGap : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (B D S T : Set V) (d : ℕ), Secure W B D d → S ⊆ B → T ⊆ B →
    S ⊆ Set.range W.nodes → T ⊆ Set.range W.nodes →
    (∀ x y, W.nodes x ∈ S → W.nodes y ∈ T → ¬far d (owner W.d x) (owner W.d y)) →
      Disjoint (vents W D S) (vents W D T)

end GroupOptimization.GeneralDeltaIP.WallGraph
