import GeneralDeltaChallenges.WallGraphCopy

/-! # An uncrossed wall compass, with an apex allowed outside the compass -/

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

def FlatCompass (a b : M → V) (A P : Set V) (n : ℕ) :=
  P ⊆ A ∧ Tied a b Set.univ (A \ P) ∧
  ∃ h, 5 ≤ h ∧ n < h ∧ h%2 = 1 ∧
    ∃ W : Drawing a b (insideEdges a b A) h, outline W = P ∧ ¬ Cross W A

def Spokes : Geometry :=
  fun a b o P n ↦ FlatCompass a b {o}ᶜ P n

def CopyCompass : Prop :=
  ∀ {M V K U : Type} (a b : M → V) (A : Set V) (c d : K → U) (B' : Set U)
    (i : V → U) (j : K → M), Copy a b A c d B' i j →
    ∀ P n, FlatCompass a b A P n → FlatCompass c d B' (i '' P) n

def AddSpokes : Prop :=
  ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M)
    (D A P : Set V) (n : ℕ),
    Zone a b X D A P → FlatCompass a b A P n → Carries (@Spokes) a b D A P n

def Twin : Prop :=
  ∀ p, ∃ h : ℕ, ∀ r, ∃ s₀, ∀ s : ℕ, s₀ ≤ s → s%2 = 1 →
    ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M),
    Live (graph a b) → DeviceClique.Lacks p (graph a b) → Drawing a b X s →
    ∃ (D : Set V) (A P : Fin 2 → Set V), D.ncard ≤ h ∧ Disjoint (A 0) (A 1) ∧
      ∀ i, Zone a b X D (A i) (P i) ∧ FlatCompass a b (A i) (P i) r

def FirstCompression : Prop := Twin → WithWall (@Spokes)

def SecondCompression : Prop := Wall.Finish (@Displayed (@Spokes))

def CompassRoute : Prop := Twin → SecondCompression → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.WallGraph
