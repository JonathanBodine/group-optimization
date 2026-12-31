import GeneralDeltaChallenges.WallGraphTile

/-! # Four exits of a crossed test -/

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

def ray (h i j g x y w : ℕ) : Fin 4 → Set (Site h) :=
  ![rect h (i+1) (i+2) y (j+1),
    rect h (i+2*g) (x+w) (j+1) (j+1),
    rect h (i+2*g-1) (i+2*g) (j+g) (y+w),
    rect h x (i+1) (j+g) (j+g)]

def Rays : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g) (d x y w i j : ℕ), Fit h x y w i j g d → Aligned W R i j →
    let L := fun k ↦ cloth W (ray h i j g x y w k)
    (∀ k, Tied a b Set.univ (L k)) ∧ Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
    (∀ k v, v ∈ Set.range R.nodes → (v ∈ L k ↔ endPoint R k v)) ∧
    (∀ z, W.nodes z ∈ L 3 ∪ L 1 → laneH x y w (owner W.d z)) ∧
    (∀ z, W.nodes z ∈ L 0 ∪ L 2 → laneV x y w (owner W.d z)) ∧
    (∃ v : Site h, col v = x ∧ W.nodes (.inl v) ∈ L 3) ∧
    (∃ v : Site h, col v = x+w ∧ W.nodes (.inl v) ∈ L 1) ∧
    (∃ v : Site h, row v = y ∧ W.nodes (.inl v) ∈ L 0) ∧
    (∃ v : Site h, row v = y+w ∧ W.nodes (.inl v) ∈ L 2)

def Crossed : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g) (D : Set V) (d x y w i j : ℕ),
    Fit h x y w i j g d → Aligned W R i j → Grounded R D → Confined W R D →
    Cross R (yard R D) → Tile W (vents W D (Set.range R.nodes)) x y w

end GroupOptimization.GeneralDeltaIP.WallGraph
