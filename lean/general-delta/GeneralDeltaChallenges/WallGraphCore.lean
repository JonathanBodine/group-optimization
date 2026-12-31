import GeneralDeltaChallenges.WallGraphCompass

/-! # Connectivity in an arbitrary subdivided wall -/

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

def core (W : Drawing a b X h) := Set.range W.nodes \ outline W

def CoreTied : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h),
    5 ≤ h → h%2 = 1 → (core W).Nonempty ∧ Tied a b X (core W)

def DrawingTied : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h),
    5 ≤ h → h%2 = 1 → (outline W).Nonempty ∧ Tied a b X (Set.range W.nodes)

end GroupOptimization.GeneralDeltaIP.WallGraph
