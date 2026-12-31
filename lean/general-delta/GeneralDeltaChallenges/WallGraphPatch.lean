import GeneralDeltaChallenges.WallGraphExterior

/-! # Coordinates and separated source rectangles -/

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

def patch (W : Drawing a b X h) (i j g : ℕ) :=
  W.nodes '' (owner W.d ⁻¹' Perimeter.box col row (i+1) (i+2*g) (j+1) (j+g))

def PatchRead : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (i j g : ℕ) (z : Tracks.Mark W.d), W.nodes z ∈ patch W i j g ↔
    i < col (owner W.d z) ∧ col (owner W.d z) ≤ i+2*g ∧
    j < row (owner W.d z) ∧ row (owner W.d z) ≤ j+g

def Coordinates : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g), Aligned W R i j →
      (∀ x y, R.nodes x = W.nodes y →
        col (owner W.d y) = i + col (owner R.d x) ∧
        row (owner W.d y) = j + row (owner R.d x)) ∧
      Set.range R.nodes ⊆ patch W i j g ∧
      (∀ z, i+2 ≤ col (owner W.d z) → col (owner W.d z)+1 < i+2*g →
        j+2 ≤ row (owner W.d z) → row (owner W.d z)+1 < j+g →
          W.nodes z ∈ Set.range R.nodes)

def Plot : Prop :=
  ∀ n r l : ℕ, ∃ g₀, ∀ {M V : Type} (a b : M → V) (X : Set M) (h g t : ℕ)
    (W : Drawing a b X h) (R : Drawing a b X g), g₀ ≤ g → t + g < h → Aligned W R t t →
      ∃ i : Fin n → ℕ, Blocks R (fun k ↦ patch W (i k) (i k) l) r ∧
        ∀ k, 1 ≤ i k ∧ i k + l < h

def Quiet : Prop :=
  ∀ p l, ∃ h₀, ∀ h : ℕ, h₀ ≤ h → ∀ {M V : Type} [Fintype M] [Fintype V]
    (a b : M → V) (X : Set M), DeviceClique.Lacks p (graph a b) → ∀ W : Drawing a b X h,
    ∃ (D : Set V) (t : ℕ), D.ncard < exteriorSize p ∧ 1 ≤ t ∧ t+l < h ∧
      Secure W (patch W t t l) D (spacing p)

end GroupOptimization.GeneralDeltaIP.WallGraph
