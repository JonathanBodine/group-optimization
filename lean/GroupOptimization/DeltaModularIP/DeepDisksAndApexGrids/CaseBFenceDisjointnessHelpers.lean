import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.WorkingSquarePerimeterHelpers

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

lemma GridPathFacts.fwork (B : CaseB W) (k : Fin (3 * B.n)) :
    W.Working (B.square k.val) ∧ ((B.square k.val).expand 2).Valid W.t := by
  have bound : (B.n : ℤ) * (B.τ + 30) + 14 ≤ W.w.s := B.largest.1
  have prod : (B.n : ℤ) * (B.τ + 30) = B.n * (B.τ + 12 : ℤ) + 18 * B.n := by ring
  have pos : (0 : ℤ) ≤ (B.n : ℤ) * (B.τ + 12) := by positivity
  have hw := (workingSquarePerimeter_aux_valid W).1
  have nest (p) (hp : p ∈ ((B.square k.val).expand 2).points) :
      p ∈ (W.w.expand (-1)).points := by
    simp only [CaseB.square, Square.expand, Square.points, Set.mem_Icc, Prod.le_def] at hp ⊢
    omega
  have incl : (B.square k.val).points ⊆ ((B.square k.val).expand 2).points := by
    intro p hp
    simp only [Square.expand, Square.points, Set.mem_Icc, Prod.le_def] at hp ⊢
    omega
  have sub : (W.w.expand (-1)).points ⊆ W.w.points := by
    intro p hp
    simp only [Square.expand, Square.points, Set.mem_Icc, Prod.le_def] at hp ⊢
    omega
  have val : ((B.square k.val).expand 2).Valid W.t :=
    ⟨by simp only [CaseB.square, Square.expand]; omega, fun p hp ↦ hw.2 (sub (nest p hp))⟩
  exact ⟨⟨⟨by simp only [CaseB.square, Square.expand]; omega, incl.trans val.2⟩,
    fun _ hp ↦ nest _ (incl hp)⟩, val⟩

lemma GridPathFacts.fboundary (W : WorkingSquares R) {S}
    (hs : S.Valid W.t) : (W.M.Q S).vertexSet ⊆ nodesIn W.D (W.M.disk W.D S) := by
  obtain ⟨_, disk, _⟩ := squareCycles R W.D W.polygonal W.t W.height W.M S hs
  intro v hv
  have hn : v ∈ R.nodes := by
    obtain ⟨e, _, h⟩ := hv
    exact h.vertex_mem
  have h : W.D.pos v ∈ frontier (W.M.disk W.D S) := by
    rw [disk.1]
    exact Or.inl ⟨_, hv, rfl⟩
  have closed : IsClosed (W.M.disk W.D S) := isClosed_closure
  exact ⟨hn, closed.frontier_subset h⟩

lemma GridPathFacts.fend (W : WorkingSquares R) {S A}
    (ha : A ∈ W.M.fenceFlaps S) : (R.nd A ∩ (W.M.Q S).vertexSet).Nonempty := by
  obtain ⟨e, he, rfl⟩ := ha
  obtain ⟨x, y, h⟩ := Graph.exists_isLink_of_mem_edgeSet he
  have link : R.nodeGraph.IsLink e x y := h.1.2
  have pair : e.2 = s(x,y) := link.2.2.2
  refine ⟨x, link.2.2.1.2 _ ?_, h.left_mem⟩
  rw [pair]
  simp

lemma GridPathFacts.fhull (B : CaseB W) (k : Fin (3 * B.n)) :
    B.fenceVertices k ⊆ R.hull (W.M.Q (B.square k.val)).vertexSet := by
  intro v hv
  obtain ⟨A, h⟩ := Set.mem_iUnion.mp hv
  obtain ⟨ha, h⟩ := Set.mem_iUnion.mp h
  exact Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨GridPathFacts.fend W ha,h⟩⟩

lemma caseBFenceDisjointness_aux_far (B : CaseB W) (i j : Fin (3 * B.n))
    (h : i < j) :
    Disjoint (R.hull (nodesIn W.D (W.M.disk W.D (B.square i.val)))) (B.fenceVertices j) ∧
      W.M.disk W.D ((B.square i.val).expand 2) ⊆ interior (W.M.disk W.D (B.square j.val)) := by
  obtain ⟨hi, exp⟩ := GridPathFacts.fwork B i
  have hj := (GridPathFacts.fwork B j).1.1
  have big : ((B.square i.val).expand 3).points ⊆ (B.square j.val).points := by
    intro p hp
    simp only [CaseB.square, Square.expand, Square.points, Set.mem_Icc, Prod.le_def] at hp ⊢
    omega
  have bigger : ((B.square i.val).expand 2).points ⊆ ((B.square j.val).expand (-1)).points := by
    intro p hp
    simp only [CaseB.square, Square.expand, Square.points, Set.mem_Icc, Prod.le_def] at hp ⊢
    omega
  have far := (squareCycles R W.D W.polygonal W.t W.height W.M _ hi.1).2.2.2.2.2 exp
  have out := (far.2.2.2 _ hj).2 big
  exact ⟨(far.2.1 _ Set.Subset.rfl _ out).mono_right (GridPathFacts.fhull B j),
    ((squareCycles R W.D W.polygonal W.t W.height W.M _ hj).2.2.1 _ exp).1 bigger⟩

end GroupOptimization.DeltaModularIP
end
