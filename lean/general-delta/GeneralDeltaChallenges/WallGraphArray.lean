import GeneralDeltaChallenges.WallGraphCell

/-! # Routing rows and columns of a square array of tiles -/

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

def Lineup {p : ℕ} (x : Fin p → ℕ) (w : ℕ) :=
  (∀ i j : Fin p, i < j → x i + w + 4 ≤ x j) ∧
  (∀ i j : Fin p, i.val + 1 = j.val → x j = x i + w + 4)

def Chain : Prop :=
  ∀ {M V : Type} (a b : M → V) (p : ℕ) (R : Fin p → Set V),
    (∀ i, Tied a b Set.univ (R i)) →
    (∀ i j : Fin p, i.val + 1 = j.val → (R i ∩ R j).Nonempty) →
      Tied a b Set.univ (⋃ i, R i)

def CrissCross : Prop :=
  ∀ {M V : Type} (a b : M → V) (p : ℕ) (R C : Fin p → Set V) (F : Requests p → Set V),
    (∀ i, Tied a b Set.univ (R i)) → (∀ i, Tied a b Set.univ (C i)) →
    Pairwise (fun i j ↦ Disjoint (R i) (R j)) → Pairwise (fun i j ↦ Disjoint (C i) (C j)) →
    (∀ i j, Disjoint (R i) (C j)) → Pairwise (fun i j ↦ Disjoint (F i) (F j)) →
    (∀ i, Contacts a b (F i) (R i.1) (C i.2)) →
    (∀ i j, i.1 ≠ j → Disjoint (F i) (R j)) →
    (∀ i j, i.2 ≠ j → Disjoint (F i) (C j)) →
      HasMinor (graph a b) (Clique.gradient p)

def TiledClique : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (p w : ℕ) (x y : Fin p → ℕ) (E : Requests p → Set V),
    Lineup x w → Lineup y w → Pairwise (fun i j ↦ Disjoint (E i) (E j)) →
    (∀ i : Requests p, Square h (x i.2) (y i.1) w ∧ x i.2+w+4 < 2*h ∧
      y i.1+w+4 < h ∧ Tile W (E i) (x i.2) (y i.1) w) →
        HasMinor (graph a b) (Clique.gradient p)

end GroupOptimization.GeneralDeltaIP.WallGraph
