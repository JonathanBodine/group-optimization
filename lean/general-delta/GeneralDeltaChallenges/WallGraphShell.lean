import GeneralDeltaChallenges.WallGraphReserve
import GeneralDeltaChallenges.WallGraphTranslate

/-! # A connected exterior surrounding a translated wall -/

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

def frame (h t g : ℕ) : Set (Site h) :=
  {v | col v ≤ t ∨ row v ≤ t ∨ t + 2*g < col v ∨ t + g < row v}

def shell (W : Drawing a b X h) (t g : ℕ) :=
  W.nodes '' (owner W.d ⁻¹' frame h t g)

def Surround : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (t g : ℕ), 4 ≤ t → t + g + 4 ≤ h →
    Tied a b (Set.range W.steps) (shell W t g) ∧
      ∀ R : Drawing a b X g, Aligned W R t t → Disjoint (Set.range R.nodes) (shell W t g)

def ClearFrame : Prop :=
  ∀ p g, ∃ h₀, ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (C : Reserve W p), h₀ ≤ h → ∃ t, 4 ≤ t ∧ t + g + 4 ≤ h ∧
      ∀ z, W.nodes z ∉ shell W t g → admissible W C.tip (spacing p) z

end GroupOptimization.GeneralDeltaIP.WallGraph
