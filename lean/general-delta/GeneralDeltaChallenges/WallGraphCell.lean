import GeneralDeltaChallenges.WallGraphTile
import GeneralDeltaChallenges.WallGraphContacts

/-! # Extending horizontal and vertical connections into the next gap -/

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

def gapH (h x y w : ℕ) := rect h (x+w) (x+w+4) (y+2) (y+w-2)
def gapV (h x y w : ℕ) := rect h (x+2) (x+w-2) (y+w) (y+w+4)

structure Cell (W : Drawing a b X h) (E : Set V) (x y w : ℕ) (A B F : Set V) : Prop where
  separate : Disjoint A B
  across : Tied a b Set.univ A
  along : Tied a b Set.univ B
  joins : Contacts a b F A B
  ordinary : F ⊆ Set.range W.nodes
  support : A ∪ B ⊆ Set.range W.nodes ∪ E
  bounds : ∀ z, W.nodes z ∈ F → owner W.d z ∈ rect h x (x+w) y (y+w)
  rowSpan : ∀ z, W.nodes z ∈ A → let u := owner W.d z
              x ≤ col u + 1 ∧ col u ≤ x+w+4 ∧ y+2 ≤ row u ∧ row u + 2 ≤ y+w
  colSpan : ∀ z, W.nodes z ∈ B → let u := owner W.d z
              y ≤ row u + 1 ∧ row u ≤ y+w+4 ∧ x+2 ≤ col u ∧ col u + 2 ≤ x+w
  firstH : ∃ u : Site h, col u = x ∧ W.nodes (.inl u) ∈ A
  firstV : ∃ u : Site h, row u = y ∧ W.nodes (.inl u) ∈ B
  nextH : cloth W (gapH h x y w) ⊆ A
  nextV : cloth W (gapV h x y w) ⊆ B

def ExtendTile : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (E : Set V) (x y w : ℕ), Square h x y w → x+w+4 < 2*h → y+w+4 < h →
    Tile W E x y w → ∃ A B F, Cell W E x y w A B F

def Neighbors : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (E E' : Set V) (x y u v w : ℕ) (A B F A' B' F' : Set V),
    Cell W E x y w A B F → Cell W E' u v w A' B' F' →
    (u = x+w+4 → v = y → (A ∩ A').Nonempty) ∧
    (v = y+w+4 → u = x → (B ∩ B').Nonempty)

end GroupOptimization.GeneralDeltaIP.WallGraph
