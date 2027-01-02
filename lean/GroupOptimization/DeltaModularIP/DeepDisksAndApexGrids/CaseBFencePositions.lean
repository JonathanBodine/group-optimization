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

/-- Theorem 8.16, claim (d). Relative to S_k for positive k, later fences
and the perimeter are outside, and earlier fences are inside. -/
theorem caseBFencePositions (B : CaseB W) :
    ∀ k : Fin (3 * B.n), 1 ≤ k.val →
      let disk := W.M.disk W.D (B.square k.val)
      (∀ k' : Fin (3 * B.n),
        (k < k' → B.fenceVertices k' ⊆ compassVertices W.D diskᶜ) ∧
        (k' < k → B.fenceVertices k' ⊆ compassVertices W.D (interior disk))) ∧
      R.H.C ⊆ compassVertices W.D diskᶜ := by
  intro k _
  have confined (j : Fin (3 * B.n)) (D : Set Sphere)
      (h : ∀ A ∈ W.M.fenceFlaps (B.square j.val), R.nd A ⊆ nodesIn W.D D) :
      B.fenceVertices j ⊆ compassVertices W.D D := by
    intro v hv
    obtain ⟨A, h'⟩ := Set.mem_iUnion.mp hv
    obtain ⟨ha, mem⟩ := Set.mem_iUnion.mp h'
    by_cases hn : v ∈ R.nodes
    · exact Or.inl (h A ha ((flapsAndNodes R).2.1 _ hn A mem))
    obtain ⟨u, hu, _⟩ := GridPathFacts.fend W ha
    exact Or.inr ⟨(R.rural.subgraph A).1 mem, hn, A, mem, u, hu, (h A ha hu).2⟩
  refine ⟨?_, ((workingSquarePerimeter W).2 _ (GridPathFacts.fwork B k).1).1⟩
  intro j
  constructor
  · intro later
    apply confined
    intro A ha v hv
    have dis := (caseBFenceDisjointness_aux_far B k j later).1
    have hn : v ∈ R.nodes := Set.mem_iUnion.mpr ⟨A, hv⟩
    have mem : v ∈ B.fenceVertices j := Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨ha, hv.1⟩⟩
    exact ⟨hn, fun inside ↦ Set.disjoint_right.mp dis mem
      (Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨⟨v, hv, hn, inside⟩, hv.1⟩⟩)⟩
  intro earlier
  apply confined
  intro A ha v hv
  obtain ⟨hj, exp⟩ := GridPathFacts.fwork B j
  have far := (squareCycles R W.D W.polygonal W.t W.height W.M _ hj.1).2.2.2.2.2 exp
  have hn : v ∈ R.nodes := Set.mem_iUnion.mpr ⟨A, hv⟩
  refine ⟨hn, (caseBFenceDisjointness_aux_far B j k earlier).2 ?_⟩
  by_contra out
  obtain ⟨u, hu, hq⟩ := GridPathFacts.fend W ha
  have dis := far.2.1 _ Set.Subset.rfl _ Set.Subset.rfl
  have hi := GridPathFacts.fboundary W hj.1 hq
  have mem : v ∈ R.hull (nodesIn W.D (W.M.disk W.D (B.square j.val))) :=
    Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨⟨u, hu, hi⟩, hv.1⟩⟩
  exact Set.disjoint_left.mp dis mem
    (Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨⟨v, hv, hn, out⟩, hv.1⟩⟩)

end GroupOptimization.DeltaModularIP
end
