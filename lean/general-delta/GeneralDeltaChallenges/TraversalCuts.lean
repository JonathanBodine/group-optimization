import GeneralDeltaChallenges.LinearWidth
import GeneralDeltaChallenges.RepairDisk

/-! # Decomposing vertex potentials at a cut of a graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Traversal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair WallGraph Clique

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E} {D D' A B C H K : Set V}
    {P L : Set (Set V)} {i j u v : V} {e : E} {m n k r w : ℕ} {x y z : Bits V}

def resting (a b : E → V) (X : Set E) :=
  {u : Bits V | ∀ e ∈ X, u (a e) = u (b e)}

def fixedSpace (a b : E → V) (X : Set E) :=
  LinearMap.ker ((restrictCoords (ZMod 2) X).comp (cuts a b))

def sumSpace (a b : E → V) (X Y : Set E) := fixedSpace a b X ⊔ fixedSpace a b Y

def resolves (a b : E → V) (X Y : Set E) (D : Set V) :=
  ∀ z : Bits V, ∃ x ∈ resting a b X, ∃ y ∈ resting a b Y, ∀ v ∉ D, x v + y v = z v

def orderCut (a b : E → V) [Fintype E] (X : Set E) := cutOrder (graph a b) X

def ResolveIff : Prop :=
  ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D : Set V),
    resolves a b X Y D ↔ onto (sumSpace a b X Y) Dᶜ

def ResolveRank : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E),
    finrank (ZMod 2) (sumSpace a b X Xᶜ) + orderCut a b X = Fintype.card V

def ResolveNext : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E) (e : E),
    Fintype.card V ≤ finrank (ZMod 2) (sumSpace a b (insert e X) Xᶜ) + orderCut a b X + 1

def ChooseLoss : Prop :=
  ∀ {V : Type} [Fintype V] (U : Space V) (D : Set V),
    onto U Dᶜ → ∃ A ⊆ D, onto U Aᶜ ∧ A.ncard + finrank (ZMod 2) U = Fintype.card V

def OneCut : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E) (w : ℕ),
    orderCut a b X ≤ w → ∃ D, D.ncard ≤ w ∧ resolves a b X Xᶜ D

def BothCuts : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E) (e : E) (w : ℕ),
    orderCut a b X ≤ w → orderCut a b (insert e X) ≤ w →
    ∃ D, D.ncard ≤ w + 1 ∧ resolves a b (insert e X) Xᶜ D ∧
      (∃ A ⊆ D, A.ncard ≤ w ∧ resolves a b X Xᶜ A) ∧
      (∃ B ⊆ D, B.ncard ≤ w ∧ resolves a b (insert e X) (insert e X)ᶜ B)

end GroupOptimization.GeneralDeltaIP.Traversal
