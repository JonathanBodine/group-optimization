module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Shared.Drawings
public import Challenges.DeltaModularIP.Shared.WorkingSquares

/-!
# Appendix D.8. Deep disks and apex grids

The compass and the node graph are multigraphs. Their vertices have the same labels, so a
node on a path of the compass is literally a vertex of the node graph. Drawings use the
complex plane and its one-point compactification.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2

open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

/-- Lemma D.18 (Flaps and nodes). A non-node lies in a unique flap with all its incident edges.
Paths from it stay there through the first node, or entirely if none. A node belongs to `R.nd A`
for every flap `A` containing it. Corners are nodes. Each flap is connected and has a node. -/
theorem flapsAndNodes (R : RuralCompass α β ι) :
    (∀ x ∈ R.K.vertexSet, x ∉ R.nodes →
      (∃! A, x ∈ (R.flap A).vertexSet) ∧
      ∀ A, x ∈ (R.flap A).vertexSet → ∀ e, R.K.Inc e x → e ∈ (R.flap A).edgeSet) ∧
    (∀ x ∈ R.nodes, ∀ A, x ∈ (R.flap A).vertexSet → x ∈ R.nd A) ∧
    (∀ P : GraphPath R.K, P.first ∉ R.nodes → ∀ A, P.first ∈ (R.flap A).vertexSet →
      (Disjoint P.vertices R.nodes ∧ P.LiesIn (R.flap A)) ∨
      ∃ i, P.UpTo (R.flap A) R.nodes i ∧ P.vertex i ∈ R.nd A) ∧
    Set.range R.H.corner ⊆ R.nodes ∧
    (∀ A, Connected (R.flap A) ∧ (R.nd A).Nonempty) := by
  sorry

/-- Lemma D.19 (Projections and hulls). Consecutive distinct nodes on a path or cycle delimit a
segment in one flap, recorded as `e.1` on the projected edge `e`. Paths between nodes project to
walks in the connected node graph. Connected subgraphs containing a node project to connected
subgraphs on their nodes. Edges joining disjoint such subgraphs persist. Hulls cover all incident
edges and are disjoint at node distance greater than two. -/
theorem projectionsAndHulls (R : RuralCompass α β ι) :
    (∀ P : GraphPath R.K, P.first ∈ R.nodes → P.last ∈ R.nodes →
      P.first ≠ P.last → Disjoint P.inner R.nodes →
      ∃ A, P.LiesIn (R.flap A) ∧ P.first ∈ R.nd A ∧ P.last ∈ R.nd A ∧
        ∃ e, R.nodeGraph.IsLink e P.first P.last ∧ e.1 = A) ∧
    (∀ P : GraphPath R.K, P.first ∈ R.nodes → P.last ∈ R.nodes →
      (P.nodeList R.nodes).IsChain R.nodeGraph.Adj) ∧
    Connected R.nodeGraph ∧
    (∀ X ≤ R.K, Connected X → (X.vertexSet ∩ R.nodes).Nonempty →
      (∃ Y ≤ R.nodeGraph, Connected Y ∧ Y.vertexSet = X.vertexSet ∩ R.nodes) ∧
      (∀ X' ≤ R.K, Connected X' → (X'.vertexSet ∩ R.nodes).Nonempty →
        Disjoint X.vertexSet X'.vertexSet → Joined R.K X.vertexSet X'.vertexSet →
        Joined R.nodeGraph (X.vertexSet ∩ R.nodes) (X'.vertexSet ∩ R.nodes)) ∧
      X.vertexSet ⊆ R.hull (X.vertexSet ∩ R.nodes) ∧
      (∀ x ∈ X.vertexSet, ∀ e, R.K.Inc e x → e ∈ R.hullEdges (X.vertexSet ∩ R.nodes))) ∧
    (∀ N ⊆ R.nodes, ∀ N' ⊆ R.nodes,
      (¬ ∃ P : GraphPath R.nodeGraph, P.first ∈ N ∧ P.last ∈ N' ∧ P.length ≤ 2) →
      Disjoint (R.hull N) (R.hull N')) := by
  sorry

/-- Lemma D.20 (Local redrawing). At a vertex of degree two or three, list the
neighbors counterclockwise. Delete the vertex and place the new vertices strictly
inside the chosen sectors, arbitrarily close to the old point, keeping the remaining
straight-edge drawing. At degree two at most one sector is selected. The indices in
`Fin d` start at zero, and `finRotate d` takes each neighbor index to its cyclic successor. -/
theorem localRedrawing [Finite α] (H : SimpleGraph α) (p : α → ℂ) (hp : Straight H p)
    (y : α) (d : ℕ) (hd : d = 2 ∨ d = 3) (neighbor : Fin d ↪ α)
    (hNeighbors : Set.range neighbor = H.neighborSet y)
    (hOrder : ∀ k l, l ≠ k → l ≠ finRotate d k →
      angle (p y) (p (neighbor k)) (p (neighbor (finRotate d k))) <
        angle (p y) (p (neighbor k)) (p (neighbor l)))
    (P : Set (Fin d)) (hP : d = 2 → P.ncard ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ p' : ({v // v ≠ y} ⊕ ↥P) → ℂ,
      Straight (redrawn H y neighbor P) p' ∧
      (∀ v, p' (.inl v) = p v.val) ∧
      ∀ k : P, ‖p' (.inr k) - p y‖ < ε ∧
        angle (p y) (p (neighbor k.val)) (p' (.inr k)) ∈
          Set.Ioo 0 (angle (p y) (p (neighbor k.val)) (p (neighbor (finRotate d k.val)))) := by
  sorry

/-- Lemma D.21 (Drawing the node graph). For the fixed rural compass with an apex,
the node graph admits a polygonal drawing in the plane. -/
theorem drawingTheNodeGraph (R : RuralCompass α β ι) :
    ∃ D : Drawing R.nodeGraph, D.Polygonal := by
  sorry

/-- Appendix D.8 (D1). In the fixed polygonal drawing of the node graph, a connected
subgraph without vertices on a cycle Q lies in one side of Q. -/
theorem connectedSubgraphInOneSide (R : RuralCompass α β ι)
    (D : Drawing R.nodeGraph) (hD : D.Polygonal) (Q X : Graph α (NodeEdge α ι))
    (hQ : Q ≤ R.nodeGraph) (cycle : IsCycle Q) (hX : X ≤ R.nodeGraph)
    (connected : Connected X) (apart : Disjoint X.vertexSet Q.vertexSet) :
    ∃ U, Side (D.image Q) U ∧ D.image X ⊆ U := by
  sorry

/-- Appendix D.8 (D2). In the fixed polygonal drawing of the node graph, an edge
off the cycle Q has its interior in one side and its ends in that side's closure. -/
theorem edgeInOneSide (R : RuralCompass α β ι) (D : Drawing R.nodeGraph) (hD : D.Polygonal)
    (Q : Graph α (NodeEdge α ι)) (hQ : Q ≤ R.nodeGraph) (cycle : IsCycle Q)
    (e : NodeEdge α ι) (x y : α) (he : R.nodeGraph.IsLink e x y) (off : e ∉ Q.edgeSet) :
    ∃ U, Side (D.image Q) U ∧ D.edge e \ {D.pos x, D.pos y} ⊆ U ∧
      D.pos x ∈ closure U ∧ D.pos y ∈ closure U := by
  sorry

/-- Appendix D.8 (D3). In the fixed polygonal drawing of the node graph, a path
between different sides of Q contains a vertex of Q. -/
theorem pathMeetsCycle (R : RuralCompass α β ι) (D : Drawing R.nodeGraph) (hD : D.Polygonal)
    (Q : Graph α (NodeEdge α ι)) (hQ : Q ≤ R.nodeGraph) (cycle : IsCycle Q)
    (P : GraphPath R.nodeGraph) (U W : Set Sphere) (hU : Side (D.image Q) U)
    (hW : Side (D.image Q) W) (hne : U ≠ W) (hx : D.pos P.first ∈ U) (hy : D.pos P.last ∈ W) :
    (P.vertices ∩ Q.vertexSet).Nonempty := by
  sorry

/-- Lemma D.22 (A grid in the node graph). The fixed rural compass admits disjoint
connected subgraphs X avoiding C, trees Y on their nodes, and corresponding joining
edges, giving the two grid models. Integer division takes the floor even for h below
20, with [t] empty whenever t is nonpositive. -/
theorem gridInTheNodeGraph (R : RuralCompass α β ι) :
    Nonempty (GridModel R (((R.H.h : ℤ) - 20) / 40)) := by
  sorry

/-- Lemma D.23 (Square cycles). Q(S) separates In(S) from Out(S) and bounds the closed disk D(S)
on the In(S) side. If T ⊆ S°, then D(T) ⊆ int D(S). Disjoint squares have disjoint disks.
A flap with a node in int D(S) has all its nodes in D(S). Each node in D(S) reaches Q(S) in D(S).
If S⁺² is a square, node sets in D(S) and outside D(S⁺²) have distance ≥ 3 and disjoint hulls.
Outside D(S⁺²) lie Y_q for q ∉ S⁺², D(T) for T disjoint from S⁺², and Q(T) for T ⊇ S⁺³. -/
theorem squareCycles (R : RuralCompass α β ι) (D : Drawing R.nodeGraph) (hD : D.Polygonal)
    (t : ℤ) (ht : t = ((R.H.h : ℤ) - 20) / 40) (M : GridModel R t) (S : Square) (hS : S.Valid t) :
    let B := M.disk D S
    let Q := M.Q S
    (∃ U W, Side (D.image Q) U ∧ Side (D.image Q) W ∧ U ≠ W ∧
      M.region D (S.expand (-1)).points ⊆ U ∧ M.region D S.pointsᶜ ⊆ W ∧ B = closure U) ∧
    ClosedDisk B (D.image Q) ∧
    (∀ S' : Square, S'.Valid t →
      (S'.points ⊆ (S.expand (-1)).points → M.disk D S' ⊆ interior B) ∧
      (Disjoint S'.points S.points → Disjoint (M.disk D S') B)) ∧
    (∀ A, R.nd A ⊆ nodesIn D B ∨ Disjoint (R.nd A) (nodesIn D (interior B))) ∧
    (∀ x ∈ nodesIn D B, ∃ P : GraphPath R.nodeGraph,
      P.first = x ∧ P.last ∈ Q.vertexSet ∧ D.path P ⊆ B) ∧
    ((S.expand 2).Valid t →
      let outside := nodesIn D (M.disk D (S.expand 2))ᶜ
      (∀ P : GraphPath R.nodeGraph, P.first ∈ nodesIn D B → P.last ∈ outside → 3 ≤ P.length) ∧
      (∀ N ⊆ nodesIn D B, ∀ N' ⊆ outside, Disjoint (R.hull N) (R.hull N')) ∧
      (∀ q : Index t, q.val ∉ (S.expand 2).points → (M.Y q).vertexSet ⊆ outside) ∧
      (∀ S' : Square, S'.Valid t →
        (Disjoint S'.points (S.expand 2).points → nodesIn D (M.disk D S') ⊆ outside) ∧
        ((S.expand 3).points ⊆ S'.points → (M.Q S').vertexSet ⊆ outside))) := by
  sorry

/-- Lemma D.24 (Separation in the compass). Every path in K from inside S to outside S meets a
vertex of Q(S). Use the disk's interior for inside and the closed disk's complement for outside. -/
theorem separationInTheCompass (R : RuralCompass α β ι) (D : Drawing R.nodeGraph)
    (hD : D.Polygonal) (t : ℤ) (ht : t = ((R.H.h : ℤ) - 20) / 40) (M : GridModel R t)
    (S : Square) (hS : S.Valid t) (P : GraphPath R.K)
    (inside : P.first ∈ compassVertices D (interior (M.disk D S)))
    (outside : P.last ∈ compassVertices D (M.disk D S)ᶜ) :
    (P.vertices ∩ (M.Q S).vertexSet).Nonempty := by
  sorry

/-- Lemma D.25 (Width of grids). At n ≥ 23(w + 1) the cut space of the n by n grid
has branch-width greater than w. So does every projection onto X containing a set Y
whose projection is the cut space of a graph H with that grid minor. The functions
a,b give the ends of H's edges. A grid of side n has n − 1 unit squares per side. -/
theorem widthOfGrids (w : ℝ) (n : ℕ) (hw : 0 ≤ w) (hn : 23 * (w + 1) ≤ n) :
    let k := n - 1
    w < branchWidth (cut (Deep.start k) (Deep.finish k)) ∧
    ∀ {E U : Type} [Fintype E] [Fintype U] (V : BinarySpace E) (Y : Set E) (a b : Y → U),
      proj V Y = cut a b → HasGridMinor a b k →
      ∀ X : Set E, Y ⊆ X → w < branchWidth (proj V X) := by
  sorry

/-! ## Claims in the proof of Theorem 8.16 -/

variable {R : RuralCompass α β ι}

/-- Theorem 8.16, claim (a). Each perimeter non-node shares a flap with a perimeter node.
The perimeter lies outside every working square S. A flap with a node in D(S) has all its nodes
in D(S_w) and misses the perimeter. Changing potentials only on its vertices `some x` leaves
the extra readings unchanged. The complement in `Set.EqOn` includes the apex `none`. -/
theorem workingSquarePerimeter (W : WorkingSquares R) :
    (∀ v ∈ R.H.C, v ∉ R.nodes →
      ∃ A, v ∈ (R.flap A).vertexSet ∧ (R.nd A ∩ R.H.C).Nonempty) ∧
    ∀ S, W.Working S →
      R.H.C ⊆ compassVertices W.D (W.M.disk W.D S)ᶜ ∧
      ∀ A, (R.nd A ∩ nodesIn W.D (W.M.disk W.D S)).Nonempty →
        R.nd A ⊆ nodesIn W.D (W.M.disk W.D W.w) ∧
        Disjoint (R.flap A).vertexSet R.H.C ∧
        ∀ a b : Option α → ZMod 2, Set.EqOn a b (some '' (R.flap A).vertexSet)ᶜ →
          R.M a = R.M b := by
  sorry

open Filter in
/-- Theorem 8.16, claim (b). Xₓ has a grid minor with s + 1 vertices per side, s = workingSide t.
Each vertex and edge of Xₓ lies in a flap with a node on a reserved tree Y_q (q ∈ x) outside D(w)
and none in int D(w). All vertices of Xₓ lie outside every working square. As t → ∞, s → ∞. -/
theorem reservedGrid (W : WorkingSquares R) :
    let X := W.reserved
    (∃ a b : X.edgeSet → α, (∀ e, X.IsLink e.val (a e) (b e)) ∧
      HasGridMinor a b (workingSide W.t).toNat) ∧
    Tendsto workingSide atTop atTop ∧
    (∀ v ∈ X.vertexSet, ∃ A, v ∈ (R.flap A).vertexSet ∧ W.ReservedFlap A) ∧
    (∀ e ∈ X.edgeSet, ∃ A, e ∈ (R.flap A).edgeSet ∧ W.ReservedFlap A) ∧
    ∀ S, W.Working S → X.vertexSet ⊆ compassVertices W.D (W.M.disk W.D S)ᶜ := by
  sorry

variable {W : WorkingSquares R}

/-- Theorem 8.16, claim (c). The 3n fences are pairwise vertex-disjoint and
miss C. All but the zeroth fence also miss every inner flap. -/
theorem caseBFenceDisjointness (B : CaseB W) :
    (Pairwise fun i j ↦ Disjoint (B.fenceVertices i) (B.fenceVertices j)) ∧
    (∀ k, Disjoint (B.fenceVertices k) R.H.C) ∧
    ∀ k : Fin (3 * B.n), 1 ≤ k.val → ∀ A ∈ B.innerFlaps,
      Disjoint (B.fenceVertices k) (R.flap A).vertexSet := by
  sorry

/-- Theorem 8.16, claim (d). Relative to S_k for positive k, later fences
and the perimeter are outside, and earlier fences are inside. -/
theorem caseBFencePositions (B : CaseB W) :
    ∀ k : Fin (3 * B.n), 1 ≤ k.val →
      let disk := W.M.disk W.D (B.square k.val)
      (∀ k' : Fin (3 * B.n),
        (k < k' → B.fenceVertices k' ⊆ compassVertices W.D diskᶜ) ∧
        (k' < k → B.fenceVertices k' ⊆ compassVertices W.D (interior disk))) ∧
      R.H.C ⊆ compassVertices W.D diskᶜ := by
  sorry

end GroupOptimization.DeltaModularIP
