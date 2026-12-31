import GeneralDeltaChallenges.WallGraphPaths

/-! # Subcubic minors inside a sufficiently wide graphical projection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

structure Model (a b : M → V) (X : Set M) (l r : E → H) (R : H → Set V) : Prop where
  live : ∀ h, (R h).Nonempty
  apart : ∀ i j v, v ∈ R i → v ∈ R j → i = j
  tied : ∀ i, Tied a b X (R i)
  crosses : ∀ e, ∃ u ∈ R (l e), ∃ v ∈ R (r e), Adj a b X u v

def Classes : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M),
    ∀ w, Tied a b X {v | signatures a b X v = w}

def GridModel : Prop :=
  ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M) (n : ℕ),
    HasMinor (project (graph a b) X) (Grid.gradient (n+4)) →
      ∃ R, Model a b X (left : Grid.Edge n → Vertex n) right R

def WallModel : Prop :=
  ∀ s, ∃ w, ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M),
    w < branchWidth (project (graph a b) X) → ∃ R, Model a b X (lo s) (hi s) R

end GroupOptimization.GeneralDeltaIP.WallGraph
