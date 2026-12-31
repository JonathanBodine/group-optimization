import GeneralDeltaChallenges.WallGraphQuota

/-! # Sparse edge supports for paths and drawn walls -/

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

def ThinPath : Prop :=
  ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (S : Set V),
    Tied a b X S → ∀ u ∈ S, ∀ v ∈ S, ∃ (Y : Set M) (T : Set V),
      Y ⊆ X ∧ T ⊆ S ∧ u ∈ T ∧ v ∈ T ∧ Tied a b Y T ∧ degree a b Y 2

def ThinDrawing : Prop :=
  ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (h : ℕ)
    (W : Drawing a b X h), degree a b (Set.range W.steps) 3

def CombineDegree : Prop :=
  ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (d : ℕ)
    {I : Type} [Fintype I] (Y : I → Set M) (t : ℕ),
    degree a b X d → (∀ i, degree a b (Y i) t) →
    degree a b (X ∪ ⋃ i, Y i) (d + Fintype.card I * t)

end GroupOptimization.GeneralDeltaIP.WallGraph
