import GeneralDeltaChallenges.LinkageBarrier

/-! # D.57. Path-width versus a disjoint family of traversals -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations WallGraph Traversal Linkage Set
open scoped Classical

variable {E V : Type} {a b : E → V} {X : Set E} {A B S D : Set V}
  {P L : Set (Set V)} {w : ℕ}


/-- Connected vertex sets witnessing paths, with L the intermediate layers. -/
def CrossingPaths : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (A B : Set V) (L P : Set (Set V)) (w : ℕ),
    linearWidth (graph a b) ≤ w → whole a b A → whole a b B → Disjoint A B →
    L.Pairwise Disjoint → (∀ Y ∈ L, whole a b Y) → w + 2 ≤ L.ncard →
    (∀ S, crosses a b A B S → ∀ Y ∈ L, meets Y S) →
    paths a b A B P → P.ncard ≤ w + 1

end GroupOptimization.GeneralDeltaIP.Astra.Disk
