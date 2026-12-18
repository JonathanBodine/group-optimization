module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Lemmas.LinkageData

/-!
# Theorem 7.2. Cycle of well-linked sets

We use the paths and linkages of Section 7.1. Giving each arc the unique label in Unit
retains parallel arcs without imposing a condition on gains.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

open GainGraphs

namespace GroupConstrainedIP

open BrambleWall

/-- Theorem 7.2 (Cycle of well-linked sets).
For w, ℓ ≥ 2 a computable elementary order bound w_c(w, ℓ) on an intersecting bramble
in a finite directed multigraph guarantees a cycle of ℓ well-linked clusters of width w.
As in Lemma C.1, HasCycle uses the clusters and joining paths of a cyclic Chain.
Taking induced subgraphs on the cluster vertices preserves all their internal linkages,
so in the whole graph one may equivalently specify just the vertex sets. -/
theorem cycleOfWellLinkedSets :
    -- The fixed-height tower can itself serve as the elementary bound. Raising the
    -- order threshold only restricts the brambles to which the conclusion applies.
    ∃ w_c : ℕ × ℕ → ℕ, Computable w_c ∧
      (∃ h, ∀ w ℓ, w_c (w, ℓ) ≤ Elementary.tower h (ℓ * w)) ∧
      ∀ w ℓ : ℕ, 2 ≤ w → 2 ≤ ℓ → ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
        (D : GainMultidigraph V E Unit) (B : Finset (Finset V)),
        IsIntersectingBramble D B → HittingNumberGe B (w_c (w, ℓ)) →
        HasCycle D (whole V E) w ℓ := by
  sorry

end GroupConstrainedIP

end GroupOptimization
