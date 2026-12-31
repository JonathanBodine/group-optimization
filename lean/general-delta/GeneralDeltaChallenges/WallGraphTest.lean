import GeneralDeltaChallenges.WallGraphCloth

/-! # Which sites and links belong to a translated test wall -/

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

def test (h i j g : ℕ) : Set (Site h) :=
  {v | i < col v ∧ col v ≤ i+2*g ∧ j < row v ∧ row v ≤ j+g ∧
    ¬(col v = i+1 ∧ row v = j+1) ∧ ¬(col v = i+2*g ∧ row v = j+g)}

def centerBox (h i j g : ℕ) := rect h (i+3) (i+2*g-2) (j+2) (j+g-1)

def TestRange : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g), 5 ≤ g → g%2 = 1 → Aligned W R i j →
      Set.range R.nodes = cloth W (test h i j g)

def CoreAnchors : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g), 5 ≤ g → g%2 = 1 → Aligned W R i j →
      core R ⊆ pad W (centerBox h i j g)

def TestEnds : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g), 5 ≤ g → g%2 = 1 → Aligned W R i j →
    ∀ k v, endPoint R k v ↔ ∃ u : Site h, W.nodes (.inl u) = v ∧
      col u = i + ![2,2*g,2*g-1,1] k ∧ row u = j + ![1,1,g,g] k

end GroupOptimization.GeneralDeltaIP.WallGraph
