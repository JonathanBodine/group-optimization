import GroupOptimization.GroupConstrainedIP.Lemmas.LiftCycle

/-!
# Theorem 7.2. Cycle of well-linked sets

We use the paths and linkages of Section 7.1. Giving each arc the unique label in Unit
retains parallel arcs without imposing a condition on gains.
-/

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
  obtain ⟨t,ht,hb,h⟩ := linkedCycleConstruction
  refine ⟨t,ht,hb,?_⟩
  intro w l hw hl V E _ _ _ D B hB ho
  have proj : SimpleIsIntersectingBramble D.digraph B := by
    refine ⟨?_,hB.2⟩
    intro S hS
    refine ⟨(hB.1 S hS).1,?_⟩
    intro x hx y hy
    obtain ⟨P,hs,hf,hv⟩ := (hB.1 S hS).2 _ hx _ hy
    refine ⟨Residual.projectPath P,hs,?_,hv⟩
    change P.toWalk.verts.getLast _ = y
    simp [walk_verts_eq,hf]
  obtain ⟨P⟩ := h w l hw hl V D.digraph B proj ho
  have sub : D.digraph ≤ Residual.graph D (whole V E) := by
    rintro x y ⟨a,hx,hy⟩
    exact ⟨a,Set.mem_univ _,hx,hy⟩
  exact Residual.liftCycle (fun _ _ ↦ ⟨trivial,trivial⟩) sub (by omega) P

end GroupConstrainedIP

end GroupOptimization
