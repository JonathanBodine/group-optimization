import GeneralDeltaChallenges.WallGraphVents

/-! # Crossings of a square inside a larger wall -/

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

structure Square (h x y w : ℕ) : Prop where
  left : 2 ≤ x
  top : 2 ≤ y
  right : x+w < 2*h
  bottom : y+w < h
  wide : 12 ≤ w

structure Fit (h x y w i j g d : ℕ) : Prop extends Square h x y w where
  smallX : x + 8 + d ≤ i
  smallY : y + 8 + d ≤ j
  bigX : i + 2*g + 8 + d ≤ x+w
  bigY : j + g + 8 + d ≤ y+w
  parity : (i+j)%2 = 0
  high : 5 ≤ g
  odd : g%2 = 1

def laneH (x y w : ℕ) (v : Site h) :=
  x ≤ col v + 1 ∧ col v ≤ x+w+1 ∧ y+2 ≤ row v ∧ row v + 2 ≤ y+w

def laneV (x y w : ℕ) (v : Site h) :=
  y ≤ row v + 1 ∧ row v ≤ y+w+1 ∧ x+2 ≤ col v ∧ col v + 2 ≤ x+w

def sideH (x y w : ℕ) (v : Site h) :=
  x ≤ col v ∧ col v ≤ x+w ∧ y+4 ≤ row v ∧ row v + 4 ≤ y+w

def sideV (x y w : ℕ) (v : Site h) :=
  y ≤ row v ∧ row v ≤ y+w ∧ x+4 ≤ col v ∧ col v + 4 ≤ x+w

structure Strand (W : Drawing a b X h) (E : Set V) (P : Site h → Prop)
    (f : Site h → ℕ) (l u : ℕ) (S : Set V) : Prop where
  tied : Tied a b Set.univ S
  uses : S ⊆ Set.range W.nodes ∪ E
  within : ∀ z, W.nodes z ∈ S → P (owner W.d z)
  start : ∃ v : Site h, f v = l ∧ W.nodes (.inl v) ∈ S
  finish : ∃ v : Site h, f v = u ∧ W.nodes (.inl v) ∈ S

def Tile (W : Drawing a b X h) (E : Set V) (x y w : ℕ) :=
  ∃ H K : Set V, Disjoint H K ∧ Strand W E (laneH x y w) col x (x+w) H ∧
    Strand W E (laneV x y w) row y (y+w) K

def BadTile : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g) (B D : Set V) (d x y w i j : ℕ),
    Fit h x y w i j g d → Aligned W R i j → Secure W B D d → Set.range R.nodes ⊆ B →
    ¬ Good W R D → Tile W (vents W D (Set.range R.nodes)) x y w

end GroupOptimization.GeneralDeltaIP.WallGraph
