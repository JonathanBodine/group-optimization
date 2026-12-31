import GeneralDeltaChallenges.WallGraphArray

/-! # Two arrays of well-separated test walls inside one protected patch -/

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

structure TestArray {p : ℕ} (h g d t l w : ℕ) (x y : Fin p → ℕ) : Prop where
  horizontal : Lineup x w
  vertical : Lineup y w
  fits : ∀ r c, Fit h (x c) (y r) w (x c + 8 + d) (y r + 8 + d) g d
  coverX : ∀ c, t ≤ x c ∧ x c + w + 4 ≤ t + 2*l
  coverY : ∀ r, t ≤ y r ∧ y r + w + 4 ≤ t + l

def TwoArrays : Prop :=
  ∀ p g d : ℕ, 5 ≤ g → g%2 = 1 → ∃ l, ∀ h t, 1 ≤ t → t+l < h →
    ∃ (w : ℕ) (x : Fin p → ℕ) (y : Fin 2 → Fin p → ℕ),
      (∀ k, TestArray h g d t l w x (y k)) ∧ ∀ i j, y 0 i + w < y 1 j

def FindTest : Prop :=
  ∀ {M V : Type} [Fintype M] (a b : M → V) (X : Set M) (h g : ℕ)
    (W : Drawing a b X h) (D : Set V) (p d t l w : ℕ) (x y : Fin p → ℕ),
    DeviceClique.Lacks p (graph a b) → Secure W (patch W t t l) D d →
    t+l < h → TestArray h g d t l w x y →
      ∃ (i : Fin p) (R : Drawing a b X g), Good W R D ∧ Stays W R ∧
        Set.range R.nodes ⊆ Set.range W.nodes ∧
        ∀ z, W.nodes z ∈ Set.range R.nodes → y i < row (owner W.d z) ∧
          row (owner W.d z) ≤ y i + w

def FirstRoute : Prop := SecondCompression → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.WallGraph
