import GeneralDeltaChallenges.WallGraphFlat
import GeneralDeltaChallenges.WallGraphEdges

/-! # Two compass regions in a graph with a specified wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

abbrev Drawing (a b : M → V) (X : Set M) (s : ℕ) := Mapping a b X (lo s) (hi s)

def WithWall (Q : Geometry) :=
  ∀ p, ∃ h : ℕ, ∀ r, ∃ s₀, ∀ s : ℕ, s₀ ≤ s → s%2 = 1 →
    ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M),
    Live (graph a b) → DeviceClique.Lacks p (graph a b) → Drawing a b X s →
    ∃ (D : Set V) (A P : Fin 2 → Set V), D.ncard ≤ h ∧ Disjoint (A 0) (A 1) ∧
      ∀ i, Zone a b X D (A i) (P i) ∧ Carries (@Q) a b D (A i) (P i) r

def FromWall : Prop := ∀ Q : Geometry, WithWall (@Q) → Flat (@Q)

def ViaWall : Prop :=
  ∀ Q : Geometry, WithWall (@Q) → Wall.Finish (@Displayed (@Q)) → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.WallGraph
