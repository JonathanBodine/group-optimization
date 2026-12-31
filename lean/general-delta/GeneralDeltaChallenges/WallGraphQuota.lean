import GeneralDeltaChallenges.WallGraphSector

/-! # Pairing marked vertices in sets of bounded degree -/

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

def degree (a b : M → V) (X : Set M) (d : ℕ) :=
  ∀ u, {v | Adj a b X u v}.ncard ≤ d

def Halve : Prop :=
  ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (S A : Set V) (d k : ℕ),
    degree a b X d → Tied a b X S → A ⊆ S → 1 ≤ k → (d+2)*k ≤ A.ncard →
    ∃ P Q : Set V, P ⊆ S ∧ Q ⊆ S ∧ Disjoint P Q ∧ Tied a b X P ∧ Tied a b X Q ∧
      k ≤ (P ∩ A).ncard ∧ k ≤ (Q ∩ A).ncard

def quota (d n : ℕ) := 2*(d+2)^n

def MatchMarks : Prop :=
  ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (S A : Set V) (d n : ℕ),
    degree a b X d → Tied a b X S → A ⊆ S → quota d n ≤ A.ncard →
    ∃ P : Fin n → Set V, Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
      ∀ i, P i ⊆ S ∧ Tied a b X (P i) ∧ 2 ≤ (P i ∩ A).ncard

end GroupOptimization.GeneralDeltaIP.WallGraph
