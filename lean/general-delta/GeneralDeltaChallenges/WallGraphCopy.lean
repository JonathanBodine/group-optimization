import GeneralDeltaChallenges.WallGraphRim

/-! # Relabelling an induced subgraph and transporting wall vertices -/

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

variable {K : Type} {c d : K → U} {B' : Set U} {i : V → U} {j : K → M}

structure Copy (a b : M → V) (A : Set V) (c d : K → U) (B' : Set U)
    (i : V → U) (j : K → M) : Prop where
  bij : Set.BijOn i A B'
  covered : ∀ e ∈ insideEdges a b A, ∃ k ∈ insideEdges c d B', j k = e
  sub : ∀ k ∈ insideEdges c d B', j k ∈ insideEdges a b A
  left : ∀ k ∈ insideEdges c d B', c k = i (a (j k))
  right : ∀ k ∈ insideEdges c d B', d k = i (b (j k))

def CopyTied : Prop :=
  ∀ {M V K U : Type} (a b : M → V) (A : Set V) (c d : K → U) (B' : Set U)
    (i : V → U) (j : K → M), Copy a b A c d B' i j →
    ∀ S ⊆ A, Tied a b Set.univ S ↔ Tied c d Set.univ (i '' S)

def CopyWall : Prop :=
  ∀ {M V K U : Type} (a b : M → V) (A : Set V) (c d : K → U) (B' : Set U)
    (i : V → U) (j : K → M), Copy a b A c d B' i j →
    ∀ h, 2 ≤ h → ∀ W : Drawing a b (insideEdges a b A) h,
    ∃ R : Drawing c d (insideEdges c d B') h, outline R = i '' outline W ∧
      ∀ k w, endPoint R k w ↔ ∃ v, endPoint W k v ∧ i v = w

end GroupOptimization.GeneralDeltaIP.WallGraph
