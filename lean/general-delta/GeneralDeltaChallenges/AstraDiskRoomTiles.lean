import GeneralDeltaChallenges.AstraDiskFlaps
import GeneralDeltaChallenges.WallGraphCloth

/-! # The grid of trees in a node graph (D.22) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set WallGraph

abbrev Squares (m : ℕ) := Fin m × Fin m

def squareStep {m : ℕ} (i j : Squares m) :=
  (i.1.val + 1 = j.1.val ∧ i.2 = j.2) ∨
  (i.1 = j.1 ∧ i.2.val + 1 = j.2.val)

/-- The branch tree at each index has exactly the nodes belonging to its
connected subgraph. Both sets of joining edges are specified by adjacency. -/
def NodeGrid {E V : Type} (a b : E → V) (H : Set E) (t : E → Set V) (R : Set V) (m : ℕ) :=
  ∃ X : Squares m → Set V, Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
    (∀ i, X i ⊆ vertices a b H ∧ Tied a b H (X i) ∧ Disjoint (X i) R ∧
      (X i ∩ nodes H t).Nonempty ∧ ∃ T : SimpleGraph ↥(X i ∩ nodes H t),
        T.IsTree ∧ ∀ u v, T.Adj u v → neighboring H t u.val v.val) ∧
    ∀ i j, squareStep i j →
      (∃ x ∈ X i, ∃ y ∈ X j, Adj a b H x y) ∧
      ∃ u ∈ X i ∩ nodes H t, ∃ v ∈ X j ∩ nodes H t, neighboring H t u v

def GridInNodeGraph : Prop :=
  ∀ {E V : Type} [Finite V] {a b : E → V} {H : Set E} {C : Set V} {t : E → Set V},
    Divides a b H C t → (∀ A ∈ t '' H, A.ncard ≤ 3) →
    ∀ h : ℕ, 2 ≤ h → Even h → ∀ W : Drawing a b H (h+1),
    (∀ i, ∃ x ∈ C, endPoint W i x) →
    NodeGrid a b H t (outline W) ((h-20)/40)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
