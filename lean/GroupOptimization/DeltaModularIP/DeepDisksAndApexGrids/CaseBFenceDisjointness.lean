import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.CaseBFenceDisjointnessHelpers
import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.WorkingSquarePerimeter

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

/-! ## Claims in the proof of Theorem 8.16 -/

variable {R : RuralCompass α β ι}

variable {W : WorkingSquares R}

/-- Theorem 8.16, claim (c). The 3n fences are pairwise vertex-disjoint and
miss C. All but the zeroth fence also miss every inner flap. -/
theorem caseBFenceDisjointness (B : CaseB W) :
    (Pairwise fun i j ↦ Disjoint (B.fenceVertices i) (B.fenceVertices j)) ∧
    (∀ k, Disjoint (B.fenceVertices k) R.H.C) ∧
    ∀ k : Fin (3 * B.n), 1 ≤ k.val → ∀ A ∈ B.innerFlaps,
      Disjoint (B.fenceVertices k) (R.flap A).vertexSet := by
  have touch (k : Fin (3 * B.n)) {A} (ha : A ∈ W.M.fenceFlaps (B.square k.val)) :
      (R.nd A ∩ nodesIn W.D (W.M.disk W.D (B.square k.val))).Nonempty := by
    obtain ⟨v, hv, h⟩ := GridPathFacts.fend W ha
    exact ⟨v, hv, GridPathFacts.fboundary W
      (GridPathFacts.fwork B k).1.1 h⟩
  have before (i j : Fin (3 * B.n)) (h : i < j) :
      Disjoint (B.fenceVertices i) (B.fenceVertices j) := by
    apply (caseBFenceDisjointness_aux_far B i j h).1.mono_left
    apply Set.iUnion_subset
    intro A
    exact Set.iUnion_subset fun ha ↦ fun _ hv ↦
      Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨touch i ha, hv⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact before i j h
    exact (before j i h).symm
  · intro k
    apply Set.disjoint_left.mpr
    intro v hv hc
    obtain ⟨A, h⟩ := Set.mem_iUnion.mp hv
    obtain ⟨ha, h⟩ := Set.mem_iUnion.mp h
    have dis := (((workingSquarePerimeter W).2 _ (GridPathFacts.fwork B k).1).2
      A (touch k ha)).2.1
    exact Set.disjoint_left.mp dis h hc
  intro k hk A ha
  let z : Fin (3 * B.n) := ⟨0, by omega⟩
  have mem : (R.nd A ∩ nodesIn W.D (W.M.disk W.D (B.square z.val))).Nonempty := by
    rcases ha with h | ⟨v, hv, hn, hi⟩
    · exact touch z h
    exact ⟨v, hv, hn, interior_subset hi⟩
  exact (caseBFenceDisjointness_aux_far B z k (show 0 < k.val from hk)).1.symm.mono_right
    (fun _ hv ↦ Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨mem, hv⟩⟩)

end GroupOptimization.DeltaModularIP
end
