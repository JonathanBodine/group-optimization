import GeneralDeltaChallenges.WallGraphSector

/-! # One source per block and a common exterior target -/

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

structure Blocked (a b : M → V) (S A T D K : Set V) : Prop where
  start : S ⊆ K
  miss : Disjoint K T
  carry : ∀ u ∈ K, ∀ v ∈ (A ∪ T) \ D, Adj a b Set.univ u v → v ∈ K

structure ReachArm (a b : M → V) (S A T : Set V) (u v : V) (R : Set V) : Prop where
  source : u ∈ S
  target : v ∈ T
  first : u ∈ R
  last : v ∈ R
  tied : Tied a b Set.univ R
  uses : R ⊆ insert u (insert v A)

def FromBlocks (a b : M → V) {I : Type} (S : I → Set V) (A T : Set V) :=
  ∃ (x y : I → V) (R : I → Set V), (∀ i, ReachArm a b (S i) A T (x i) (y i) (R i)) ∧
    Pairwise (fun i j ↦ Disjoint (R i) (R j))

def BlockMenger : Prop :=
  ∀ {M V I : Type} [Fintype V] [Fintype I] (a b : M → V)
    (S : I → Set V) (A T : Set V), Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
    (∀ i, Disjoint (S i) (A ∪ T)) → Disjoint A T →
    FromBlocks a b S A T ∨ ∃ (i : I) (D K : Set V),
      D ⊆ A ∪ T ∧ D.ncard < Fintype.card I ∧ Blocked a b (S i) A T D K

end GroupOptimization.GeneralDeltaIP.WallGraph
