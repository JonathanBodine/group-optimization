import GeneralDeltaChallenges.WallGraphTile

/-! # Separating one anchor inside a test from an anchor outside -/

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

structure Bar (S : Set (Site h)) (P : Site h → Prop) (f : Site h → ℕ)
    (l u : ℕ) : Prop where
  tied : BoxGrid.Tied (lo h) (hi h) S
  within : ∀ v ∈ S, P v
  start : ∃ v ∈ S, f v = l
  finish : ∃ v ∈ S, f v = u

structure Wings (S T : Set (Site h)) (P : Site h → Prop) (f : Site h → ℕ)
    (l u : ℕ) (v z : Site h) : Prop where
  first : BoxGrid.Tied (lo h) (hi h) S
  last : BoxGrid.Tied (lo h) (hi h) T
  within : ∀ v ∈ S ∪ T, P v
  start : ∃ v ∈ S ∪ T, f v = l
  finish : ∃ v ∈ S ∪ T, f v = u
  holds : (v ∈ S ∧ z ∈ T) ∨ (v ∈ T ∧ z ∈ S)

def AcrossH (x y w : ℕ) (v z : Site h) :=
  ∃ F S T, Disjoint F (S ∪ T) ∧ Bar F (sideH x y w) col x (x+w) ∧
    Wings S T (sideV x y w) row y (y+w) v z

def AcrossV (x y w : ℕ) (v z : Site h) :=
  ∃ F S T, Disjoint F (S ∪ T) ∧ Bar F (sideV x y w) row y (y+w) ∧
    Wings S T (sideH x y w) col x (x+w) v z

def middle (x y w : ℕ) (z : Site h) :=
  x+4 ≤ col z ∧ col z + 4 ≤ x+w ∧ y+4 ≤ row z ∧ row z + 4 ≤ y+w

def Straight : Prop :=
  ∀ h x y w i j g d, Fit h x y w i j g d → ∀ v z : Site h,
    v ∈ centerBox h i j g → middle x y w z →
    (col z ≤ i ∨ i+2*g < col z ∨ row z ≤ j ∨ j+g < row z) →
      AcrossH x y w v z ∨ AcrossV x y w v z

def Turned : Prop :=
  ∀ h x y w i j g d, Fit h x y w i j g d → ∀ v z : Site h,
    v ∈ centerBox h i j g → middle x y w z →
    ((col z = i+1 ∧ row z = j+1) ∨ (col z = i+2*g ∧ row z = j+g)) →
      AcrossH x y w v z

def Barriers : Prop :=
  ∀ h x y w i j g d, Fit h x y w i j g d → ∀ v z : Site h,
    v ∈ centerBox h i j g → middle x y w z → z ∉ test h i j g →
      AcrossH x y w v z ∨ AcrossV x y w v z

end GroupOptimization.GeneralDeltaIP.WallGraph
