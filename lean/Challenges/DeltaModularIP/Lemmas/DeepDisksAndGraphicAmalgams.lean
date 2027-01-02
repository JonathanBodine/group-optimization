module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Regularity
public import Challenges.DeltaModularIP.Shared.ApexWalls
public import Challenges.DeltaModularIP.Shared.Drawings
public import Challenges.DeltaModularIP.Shared.Walls
public import Challenges.DeltaModularIP.Shared.Disks
public import Challenges.DeltaModularIP.Shared.Charts
public import Challenges.DeltaModularIP.Shared.BoundarySystems

/-!
# From a wall to a deep disk and graphic amalgams across a disk

Sections 8 and 9. Edge labels distinguish parallel edges and loops. The ordered ends
`Graph.tail` and `Graph.head` correspond to `left` and `right` in `DiskAmalgam.Multigraph`.
Both path types list distinct vertices and edges. Sums of index types keep the labels disjoint.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

/-! ## From a wall to a deep disk

In Definition 8.1 (Attached readings), `Attached` requires connectivity and `Readings` includes
the zero-sum law. In Lemma D.3 (Readings under pins), `RegularPatches.Attached` includes both.
Each presentation uses one potential a with gradient x and w · z = a · Pz for every z in T.
For finite F, `Parts` and `RegularPatches.PartDecomposition` express the direct sum by closure
under restriction to each part followed by extension by zero. Summing these restrictions
recovers the vector, and disjoint supports give uniqueness. Definition 8.1 uses `active` with Z = ∅.
-/

/-- Lemma 8.2 (Disjoint nonsingular blocks). Nonsingularity of a square block, independent of
its indexing. -/
def nonsingular [Fintype I] [Fintype J] (A : Matrix I J K) (X : Set I) (Y : Set J) :=
  X.ncard = Y.ncard ∧ (A.submatrix (Subtype.val : X → I) (Subtype.val : Y → J)).rank = X.ncard

/-- Lemma 8.2 (Disjoint nonsingular blocks). Largest simultaneous witness for q disjoint blocks.
-/
def witnessSize [Fintype I] [Fintype J] (A : Matrix I J K) (q : ℕ) :=
  sSup {t | ∃ (X : Set I) (Y : Fin q → Set J), X.ncard = t ∧
    Pairwise (Disjoint on Y) ∧ ∀ i, nonsingular A X (Y i)}

/-- Lemma 8.2 (Disjoint nonsingular blocks). Least rank of a change to fewer than q nonzeros per
row. -/
def sparseRank [Fintype J] (A : Matrix I J K) (q : ℕ) :=
  sInf {ρ | ∃ B : Matrix I J K, (∀ i, (support (B i)).ncard < q) ∧ (A-B).rank = ρ}

/-- Lemma 8.2 (Disjoint nonsingular blocks). The largest common row set for q
disjoint blocks and the least rank of a change to sparse rows bound one another. -/
theorem disjointNonsingularBlocks [Fintype I] [Fintype J] (A : Matrix I J K)
    (q : ℕ) (hq : 1 ≤ q) :
    let t := witnessSize A q
    let ρ := sparseRank A q
    t ≤ q*ρ ∧ ρ ≤ (q+1)*t := by
  sorry

/-- Lemma 8.3 (Connected sets at marked clusters). Both coordinates stay at least d away from
either end. -/
def deep (d : ℕ) (p : GridPoint n) :=
  d ≤ p.1.val ∧ p.1.val + d ≤ n ∧ d ≤ p.2.val ∧ p.2.val + d ≤ n

/-- Lemma 8.3 (Connected sets at marked clusters). Values in a group are linked by a chain of
small gaps. -/
def grouped (gap : ℕ) (S : Set (Fin (n+1))) :=
  Relation.ReflTransGen (fun (i j : Fin (n+1)) ↦ i ∈ S ∧ j ∈ S ∧ Nat.dist i.val j.val ≤ gap)

/-- Lemma 8.3 (Connected sets at marked clusters). A cluster is a nonempty product cell on the
marked points. -/
def clusters (gap : ℕ) («Π» : Set (GridPoint n)) : Set (Set (GridPoint n)) :=
  {D | ∃ p ∈ «Π», D = {q ∈ «Π» | grouped gap (Prod.fst '' «Π») p.1 q.1 ∧
    grouped gap (Prod.snd '' «Π») p.2 q.2}}

/-- Lemma 8.3 (Connected sets at marked clusters). Forget which of the two endpoints receives
which mark when identifying the cluster assigned to a vertex or an edge. -/
def assignedCluster (vertex : U → Option (Set (GridPoint n)))
    (edge : E → Option (GridPoint n × GridPoint n)) : U ⊕ E → Option (Set (GridPoint n)) :=
  Sum.elim vertex fun e ↦ (edge e).map fun xy ↦ {xy.1,xy.2}

/-- Lemma 8.3 (Connected sets at marked clusters). Partial injective assignments to vertices and
edges. An edge cluster has two points, ordered by the ends of the edge. Unassigned clusters are
forbidden. -/
structure Assignment («Σ» : Graph U E) (gap : ℕ) («Π» : Set (GridPoint n)) where
  vertex : U → Option (Set (GridPoint n))
  edge : E → Option (GridPoint n × GridPoint n)
  valid : ∀ i D, assignedCluster vertex edge i = some D → D ∈ clusters gap «Π»
  distinct : ∀ i j D, assignedCluster vertex edge i = some D →
    assignedCluster vertex edge j = some D → i = j
  two : ∀ e p, edge e = some p → p.1 ≠ p.2

/-- Lemma 8.3 (Connected sets at marked clusters). The points prescribed to a vertex include its
ends of assigned edges. -/
def Assignment.points {gap : ℕ} {«Π» : Set (GridPoint n)} (A : Assignment G gap «Π») (v : U) :=
  {p | (∃ D, A.vertex v = some D ∧ p ∈ D) ∨ ∃ e x y, A.edge e = some (x,y) ∧
    ((G.tail e = v ∧ x = p) ∨ (G.head e = v ∧ y = p))}

/-- Lemma 8.3 (Connected sets at marked clusters). Branch sets of a simple graph minor, with an
edge for each adjacency. -/
def Model {X Y : Type} (G : Graph U E) (H : Graph X Y) (B : X → Set U) :=
  Pairwise (Disjoint on B) ∧ (∀ i, G.connected (B i) Set.univ) ∧
    ∀ e, ∃ f x y, x ∈ B (H.tail e) ∧ y ∈ B (H.head e) ∧ G.joins f x y

/-- Lemma 8.3 (Connected sets at marked clusters). The grid contains disjoint
connected sets realizing the plane graph with exactly the prescribed marked points.
The grid side is n+1. -/
theorem connectedSetsAtMarkedClusters (num : ℕ) (hnum : 1 ≤ num) :
    ∃ gap dep : ℕ, 4 ≤ gap ∧ 4 ≤ dep ∧
      ∀ {n : ℕ} (marked : Set (GridPoint n)), 2*dep+1 ≤ n+1 → marked.ncard ≤ num →
      (∀ p ∈ marked, deep dep p) →
      ∀ {U E : Type} [Fintype U] [Fintype E] (Γ : Graph U E), SimplePlane Γ →
      Fintype.card U ≤ num → Fintype.card E ≤ num → ∀ A : Assignment Γ gap marked,
      ∃ B, Model (grid n) Γ B ∧ ∀ v, B v ∩ marked = A.points v := by
  sorry

/-- Lemma 8.4 (Sparse readings at separated vertices). Complete graph on p vertices. -/
def clique (p : ℕ) : Graph (Fin p) (CliqueEdge p) :=
  ⟨fun e ↦ e.val.1, fun e ↦ e.val.2⟩

/-- Lemma 8.4 (Sparse readings at separated vertices). Exclusion of the gradient space in every
orientation and labelling. -/
def excludes (V : Submodule K (E → K)) (p : ℕ) :=
  ∀ rev, ¬ CoordinateMinor V (LinearMap.range (((clique p).orient rev).gradient K))

/-- Lemma 8.4 (Sparse readings at separated vertices). The space X_A has its grid gradient
followed by the readings Aa. -/
def gridReadings (A : Matrix I (GridPoint n) K) (rev : GridEdge n → Bool) :=
  let D := ((grid n).orient rev).gradient K
  LinearMap.range (LinearMap.pi (Sum.elim
    (fun e ↦ (LinearMap.proj e).comp D) (fun i ↦ (LinearMap.proj i).comp A.mulVecLin)))

/-- Lemma 8.4 (Sparse readings at separated vertices). Separation is measured in the maximum
norm. -/
def separated (c : ℕ) («Π» : Set (GridPoint n)) :=
  «Π».Pairwise fun x y ↦ c ≤ max (Nat.dist x.1.val y.1.val) (Nat.dist x.2.val y.2.val)

/-- Lemma 8.4 (Sparse readings at separated vertices). On deep vertices a bounded rank change
suffices. In characteristic zero, replacing at most k columns by zero also suffices. -/
def sparseOn (A : Matrix I (GridPoint n) K) («Π» : Set (GridPoint n)) (k : ℕ) :=
  let B := A.submatrix id (Subtype.val : «Π» → GridPoint n)
  (∃ M : Matrix I «Π» K, M.rank ≤ k ∧ ∀ i, (support ((B+M) i)).ncard ≤ 1) ∧
  (CharZero K → ∃ D ⊆ «Π», D.ncard ≤ k ∧ ∀ i, (support (A i) ∩ («Π» \ D)).ncard ≤ 1)

/-- Lemma 8.4 (Sparse readings at separated vertices). The changed rows meet at most one shore
of the partition. -/
def splitOn (A : Matrix I (GridPoint n) K) («Π» S : Set (GridPoint n)) (k : ℕ) :=
  let B := A.submatrix id (Subtype.val : «Π» → GridPoint n)
  ∃ M : Matrix I «Π» K, M.rank ≤ k ∧ ∀ i, ∀ u v : «Π», u.val ∈ S → v.val ∉ S →
    (B+M) i u = 0 ∨ (B+M) i v = 0

/-- Lemma 8.4 (Sparse readings at separated vertices). The same separation and rank bounds
work over all fields. If all marks are deep, a change of rank at most `k` leaves at most one
nonzero per row. In characteristic zero it suffices to zero at most `k` columns. For a partition
of the marks into two shores, only `S` must be deep. A change of rank at most `k` then leaves
no row meeting both shores. The final clique exclusion needs no ratio hypothesis. -/
theorem sparseReadingsAtSeparatedVertices (p b ω : ℕ) (hp : 5 ≤ p) (hω : 2 ≤ ω) :
    (∃ sep k : ℕ, 1 ≤ sep ∧ 1 ≤ k ∧ ∀ {K I : Type} [Field K] [Fintype I] {n : ℕ},
      2 ≤ n+1 → ∀ (rev : GridEdge n → Bool) (A : Matrix I (GridPoint n) K),
      (∀ i, ∑ j, A i j = 0) →
      let X := gridReadings A rev
      (ratios X).Finite → (ratios X).ncard ≤ ω →
      (∃ W, dist X W ≤ b ∧ excludes W p) →
      ∀ marked : Set (GridPoint n), separated sep marked →
        ((∀ v ∈ marked, deep sep v) → sparseOn A marked k) ∧
        (∀ S ⊆ marked, (∀ v ∈ S, deep sep v) → splitOn A marked S k)) ∧
    (∀ {K E : Type} [Field K] [Fintype E] (V W : Submodule K (E → K)),
      dist V W ≤ b → excludes W p → excludes V (p+4*b)) := by
  sorry

/-- Lemma 8.5 (Simultaneous block decompositions). A batching partitions its batched marks and
designates flexible batches. -/
structure Batching (O : Type) where
  batches : Set (Set O)
  nonempty : ∀ B ∈ batches, B.Nonempty
  disjoint : batches.Pairwise Disjoint
  flexible : Set (Set O)
  sub : flexible ⊆ batches

/-- Lemma 8.5 (Simultaneous block decompositions). Each list completes the same positions `Y`
to a basis. In `Bool × Fin m`, `false` selects Π₁, whose batches are flexible, and `true`
selects Π₂. The second index gives the position in the list. The embedding `B` makes all
`2m` batches distinct across both lists. Full row rank and the size of `Y` give the basis test. -/
def Batching.witness [Fintype I] [Fintype F] [Fintype O] (D : Batching O)
    (A : Matrix I (F ⊕ O) K) (m : ℕ) :=
  ∃ (Y : Set F) (marks : Bool → Fin m → O) (B : Bool × Fin m ↪ Set O),
    Y.ncard + m = Fintype.card I ∧
    (∀ b i, B (b,i) ∈ D.batches ∧ marks b i ∈ B (b,i)) ∧
    (∀ i, B (false,i) ∈ D.flexible) ∧ ∀ b,
      let cols : Set (F ⊕ O) := Sum.inl '' Y ∪ Sum.inr '' Set.range (marks b)
      (A.submatrix id (Subtype.val : cols → F ⊕ O)).rank = Fintype.card I

/-- Lemma 8.5 (Simultaneous block decompositions). Each surviving flexible batch names its
block. The value none names the residual block. Rows follow their identity positions. -/
def Batching.blocks (D : Batching O) (A : Matrix I (F ⊕ O) K) (ι : I → F) (k : ℕ) :=
  ∃ X ⊆ D.batches, X.ncard ≤ 2*k ∧
    ∃ block : F → Option (Set O),
      (∀ f B, block f = some B → B ∈ D.flexible \ X) ∧
      (∀ i f, block (ι i) ≠ block f → A i (.inl f) = 0) ∧
      ∀ B ∈ D.batches \ X, ∀ u ∈ B, ∀ i,
        block (ι i) ≠ (if B ∈ D.flexible then some B else none) → A i (.inr u) = 0

/-- Lemma 8.5 (Simultaneous block decompositions). The recurrence for hⱼ, with qⱼ computed at
each step. -/
def blockBound (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => let h := blockBound k j
           let q := 2*k+h
           h+q+4*q^2

/-- Lemma 8.5 (Simultaneous block decompositions). Discard at most 2k batches
in each batching. A single change of rank at most 2^t hₜ vanishes on the identity
and makes all off-block entries zero simultaneously in the surviving decompositions. -/
theorem simultaneousBlockDecompositions [Fintype I] [Fintype F] [Fintype O]
    (A : Matrix I (F ⊕ O) K) (ι : I ↪ F) (hid : A.submatrix id (Sum.inl ∘ ι) = 1)
    (t k : ℕ) (D : Fin t → Batching O) (hw : ∀ i m, (D i).witness A m → m ≤ k) :
    ∃ B : Matrix I (F ⊕ O) K, B.rank ≤ 2^t * blockBound k t ∧
      (∀ i j, B i (.inl (ι j)) = 0) ∧ ∀ i, (D i).blocks (A-B) ι k := by
  sorry

/-- Lemma 8.6 (Regular patches). Removing a quarter, rounded up, at each side. -/
def Square.half (S : Square r) : Set (Point r) :=
  let d := (S.side+3)/4
  {p | S.x+d ≤ p.val.1 ∧ p.val.1+d < S.x+S.side ∧
       S.y+d ≤ p.val.2 ∧ p.val.2+d < S.y+S.side}

/-- Lemma 8.6(1) (Regular patches). Simultaneous injection on chosen vertices and on a remote
path. -/
def patchTest [Fintype U] (H : Wall G r) (A : Readings (ZMod 2) U F) (m : ℕ) :=
  ∃ (S : Square r) (f : ↥(H.omittedᶜ)) (p : Fin m ↪ Point r) (u : Fin m → U) (Y₀ : Set F),
    S.points.ncard = S.side^2 ∧ f.val.val.1 ∉ S.points ∧ f.val.val.2 ∉ S.points ∧
    (∀ i, p i ∈ S.half ∧ H.owns (p i) (u i)) ∧ finrank (ZMod 2) (pins A.T Y₀) = m ∧
    ∀ z : A.T, z.val ∈ pins A.T Y₀ →
      ((∀ i, A.P z (u i) = 0) → z = 0) ∧
      ((∀ v ∈ (H.route f).internal, A.P z v = 0) → z = 0)

/-- Lemma 8.6(2) (Regular patches). Locality at nonexceptional central wall vertices. -/
def localParts (H : Wall G r) {T : BinarySpace F} (P : T →ₗ[ZMod 2] Bits U)
    (Q : Set (Set F)) (X : Set (Point r)) (a : ℕ) :=
  ∀ q ∈ Q, ((active H P q ∅ \ X) ∩ central r 1000).Nonempty →
    diameterAtMost (active H P q ∅ \ X) a

/-- Lemma 8.6 (Regular patches). Common assumptions on the oriented wall, L and the binary
readings. -/
def patchData [Fintype U] [Fintype E] [Fintype F] (D p b : ℕ) (H : Wall G r)
    (L : RationalSpace (E ⊕ F)) (A : Readings (ZMod 2) U F) (V : BinarySpace (E ⊕ F)) :=
  H.whole ∧ H.omitted = ∅ ∧ H.forward ∧ μ L ≤ D ∧
    L.map (read ℚ Sum.inl) = LinearMap.range (G.gradient ℚ) ∧ excludes (bin L) p ∧
    Attached G A V ∧ dist (bin L) V ≤ b

/-- Lemma 8.6(2) (Regular patches). The refinement, the allowed change of P and the regular
patch. -/
def changedPatch [Fintype U] [Fintype F] (H : Wall G r) (L : RationalSpace (E ⊕ F))
    (A : Readings (ZMod 2) U F) (Q : Set (Set F)) (X : Set (Point r)) (a B : ℕ) (η : ℝ) :=
  ∃ (Q' : Set (Set F)) (P' : A.T →ₗ[ZMod 2] Bits U) (hz : ∀ z, ∑ v, P' z v = 0)
      (o : Point r) (S : Square r) (V' : BinarySpace (E ⊕ F)),
    Parts A.T Q' ∧ (∀ q' ∈ Q', ∃ q ∈ Q, q' ⊆ q) ∧
    finrank (ZMod 2) (LinearMap.range (P'-A.P)) ≤ B ∧
    (∀ z u, P' z u ≠ A.P z u → u = H.vertex o ∨ ∃ v ∈ X, H.owns v u) ∧
    (∃ c, corner c ∧ wallDist o c ≤ 5) ∧ η*r ≤ S.side ∧ S.points.ncard = S.side^2 ∧
    S.points ⊆ central r 1000 ∧ Disjoint S.points X ∧ Attached G ⟨A.T,P',hz⟩ V' ∧
    regularOn H P' V' Q' S o a ∧ dist (bin L) V' ≤ B

/-- Lemma 8.6 (Regular patches). Bound simultaneous readings into a remote wall
path. Under locality, refine the parts and change only exceptional coordinates
and one vertex near a corner to obtain a large regular patch. -/
theorem regularPatches (D p b : ℕ) (hD : 2 ≤ D) (hp : 5 ≤ p) :
    (∃ h : ℕ, ∀ {U E F : Type} [Fintype U] [Fintype E] [Fintype F]
      {r : ℕ} {G : Graph U E} (H : Wall G r) (L : RationalSpace (E ⊕ F))
      (A : Readings (ZMod 2) U F) (V : BinarySpace (E ⊕ F)),
      patchData D p b H L A V → ∀ m, patchTest H A m → m ≤ h) ∧
    (∀ a₀ : ℕ, 1 ≤ a₀ → ∃ (η₀ : ℝ) (B₁ r₁ : ℕ), 0 < η₀ ∧
      ∀ {U E F : Type} [Fintype U] [Fintype E] [Fintype F]
      {r : ℕ} {G : Graph U E} (H : Wall G r) (L : RationalSpace (E ⊕ F))
      (A : Readings (ZMod 2) U F) (V : BinarySpace (E ⊕ F)),
      r₁ ≤ r → patchData D p b H L A V →
      ∀ Q X, Parts A.T Q → X.ncard ≤ a₀ → localParts H A.P Q X a₀ →
      changedPatch H L A Q X a₀ B₁ η₀) := by
  sorry

/-- Theorem 8.7 (Regular square). A rational wall in any orientation with bounded
maximal-minor ratio and clique-free binary reduction has nearby local readings
and a regular square of side at least ηr avoiding the exceptions. -/
theorem regularSquare (D p : ℕ) (hD : 2 ≤ D) (hp : 5 ≤ p) :
    ∃ (a b r₀ : ℕ) (η : ℝ), 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r₀ ∧ 0 < η ∧
    ∀ {U E F : Type} [Fintype U] [Fintype E] [Fintype F] {r : ℕ} {G : Graph U E},
    max 4 r₀ ≤ r → ∀ (H : Wall G r) (L : RationalSpace (E ⊕ F)),
    H.whole → H.omitted = ∅ → μ L ≤ D →
    L.map (read ℚ Sum.inl) = LinearMap.range (G.gradient ℚ) → excludes (bin L) p →
    ∃ (A : Readings (ZMod 2) U F) (V : BinarySpace (E ⊕ F)) (Q : Set (Set F))
      (X : Set (Point r)) (S : Square r) (o : Point r),
      Attached G A V ∧ dist (bin L) V ≤ b ∧ Parts A.T Q ∧ X.ncard ≤ a ∧
      localParts H A.P Q X a ∧ η*r ≤ S.side ∧ S.points.ncard = S.side^2 ∧
      S.points ⊆ central r 1000 ∧ Disjoint S.points X ∧
      (∃ c, corner c ∧ wallDist o c ≤ 5) ∧ regularOn H A.P V Q S o a := by
  sorry

/-! ### Graph-minor inputs and plane topology

For even `h ≥ 2`, shifting both coordinates by one identifies a wall of height `h` with a wall
of order `h+1`, written `Wall Γ (h+1)` with `fullWall`. Its paths list the successive vertices and
edges of `PlaneWall.Wall` on valid links. The rim consists of the vertices on paths incident with
just one brick. Both compass definitions add to `Wall.rim` the vertices reachable from the
interior without meeting the rim.

Here `rural` takes the compass as the whole graph. In Appendix D.7, `PlaneWall.Rural` uses its
vertex and edge sets in the ambient graph. In both incidence graphs one vertex class consists
of the flaps and the other is the union of their node sets. A shared node occurs just once.
-/

/-- Theorem 8.8 (Walls or bounded branch-width). Either the graph contains an
h-wall or it has a bounded branch decomposition and its cut space has bounded
branch-width. With at most one edge that width is zero. -/
theorem wallsOrBoundedBranchWidth (h : ℕ) (hh : 2 ≤ h) (he : Even h) :
    ∃ w : ℕ, ∀ {U E : Type} [Fintype U] [Fintype E] (Γ : Graph U E),
      (2 ≤ Fintype.card E → (∃ H : Wall Γ (h+1), fullWall H) ∨
        (BranchTree Γ w Set.univ ∧ branchWidth Γ.cut ≤ w)) ∧
      (Fintype.card E ≤ 1 → branchWidth Γ.cut = 0 ∧ 0 ≤ w) := by
  sorry

open PlaneWall (Sphere)

/-- Theorems 8.9–8.10 (Flat dividing subwalls and rural divisions).
An endpoint array with the vertex count. -/
def graphCode {u m : ℕ} (G : Graph (Fin u) (Fin m)) : Value :=
  .pair (.idx u) (.vec m fun e ↦ .pair (.idx (G.tail e).val) (.idx (G.head e).val))

/-- Theorems 8.9–8.10 (Flat dividing subwalls and rural divisions).
Encode a subset by its increasing list of indices. -/
def setCode {u : ℕ} (S : Set (Fin u)) : Value :=
  let l := S.toFinset.sort (· ≤ ·)
  .vec l.length fun i ↦ .idx (l.get i).val

namespace GraphRAM

/-- Theorems 8.9–8.10 (Flat dividing subwalls and rural divisions).
A flat array of indices encodes the same input or output as the
Appendix A program. Tags 0 and 1 encode bits, 2 an index, 3 a pair and 4 a vector.
The vector length precedes its entries. There is no encoding for a rational register. -/
inductive Layout : Value → List ℕ → Prop
  | bit (b : Bool) : Layout (.bit b) [b.toNat]
  | idx (i : ℕ) : Layout (.idx i) [2, i]
  | pair {x y a b} (hx : Layout x a) (hy : Layout y b) : Layout (.pair x y) (3 :: (a ++ b))
  | vec {n : ℕ} {f : Fin n → Value} {a : Fin n → List ℕ} (h : ∀ i, Layout (f i) (a i)) :
      Layout (.vec n f) (4 :: n :: (List.ofFn a).flatten)

/-- Theorems 8.9–8.10 (Flat dividing subwalls and rural divisions).
A finite program of index instructions. Load and store use the
address held in a cell. A branch jumps to a fixed instruction if the comparison succeeds. -/
inductive Instruction where
  | one (dst : ℕ)
  | load (dst addr : ℕ)
  | store (addr src : ℕ)
  | add (dst x y : ℕ)
  | sub (dst x y : ℕ)
  | mul (dst x y : ℕ)
  | branchLT (x y target : ℕ)

/-- Theorems 8.9–8.10 (Flat dividing subwalls and rural divisions).
Each instruction takes one step. The program counter `pc` advances by one unless a branch
is taken. A store overwrites just one cell. -/
def step (pc : ℕ) (mem : ℕ → ℕ) : Instruction → ℕ × (ℕ → ℕ)
  | .one dst => (pc+1, update mem dst 1)
  | .load dst addr => (pc+1, update mem dst (mem (mem addr)))
  | .store addr src => (pc+1, update mem (mem addr) (mem src))
  | .add dst x y => (pc+1, update mem dst (mem x + mem y))
  | .sub dst x y => (pc+1, update mem dst (mem x - mem y))
  | .mul dst x y => (pc+1, update mem dst (mem x * mem y))
  | .branchLT x y target => (if mem x < mem y then target else pc+1, mem)

/-- Theorems 8.9–8.10 (Flat dividing subwalls and rural divisions).
`pc i` is the program counter after `i` steps. It starts at zero and halts just past the last
instruction. Cell zero holds the input length initially and the output length at termination.
The other cells start with the input followed by zeros. All cells, including indirect addresses,
stay bounded. -/
def Exec (code : List Instruction) (time bound : ℕ) (input out : Value) : Prop :=
  ∃ (src dst : List ℕ) (t : ℕ) (pc : ℕ → ℕ) (mem : ℕ → ℕ → ℕ),
    Layout input src ∧ Layout out dst ∧ t ≤ time ∧ pc 0 = 0 ∧
    (∀ j, mem 0 j = ((src.length :: src)[j]?).getD 0) ∧
    (∀ i < t, ∃ op, code[pc i]? = some op ∧ step (pc i) (mem i) op = (pc (i+1), mem (i+1))) ∧
    pc t = code.length ∧ (∀ i ≤ t, ∀ j, mem i j ≤ bound) ∧
    mem t 0 = dst.length ∧ ∀ j : Fin dst.length, mem t (j.val+1) = dst.get j

end GraphRAM

/-- Theorems 8.9–8.10 (Flat dividing subwalls and rural divisions).
From `start input` pass just the index 1 and the graph data to q.
These inputs contain no registers. No instruction creates a register from bits or indices,
and the word charge bounds each index by value. The projections and pairing are charged. -/
def graphProgram (q : Program) : Program :=
  let left : Program := .code (.rational (.prim .fst))
  let right : Program := .code (.rational (.prim .snd))
  .comp (.pair (.comp left left) right) q

/-- Theorems 8.9–8.10 (Flat dividing subwalls and rural divisions).
The same answer is obtained in polynomially many Appendix A
operations and in O(n_V n_E) random-access steps. Copying a vector to change one entry
can take many Appendix A operations. One degree d suffices for the polynomial bounds on
operations, word charge and RAM indices. The register-width exponent is e. -/
def graphRun (q : Program) (code : List GraphRAM.Instruction) (c d e u m : ℕ)
    (input : Value) (accept : Value → Prop) : Prop :=
  StrongRun (graphProgram q) d e (u + m) input fun out ↦
    (∃ t, Interface.Operations (graphProgram q) (start input) t out ∧ t ≤ (u+m+2)^d) ∧
    GraphRAM.Exec code (c * (u+1) * (m+u+1)) ((u+m+2)^d) input out ∧ accept out

/-- Theorem 8.9 (Flat dividing subwalls). Record the steps and one pair per vertex.
Original vertices have one-based coordinates. The pair (0, 0) marks all others. -/
def wallCode {u m : ℕ} {Γ : Graph (Fin u) (Fin m)} (H : Wall Γ r) : Value :=
  .pair (setCode H.steps) (.vec u fun v ↦
    if hv : ∃ p, H.vertex p = v then
      .pair (.idx hv.choose.val.1) (.idx hv.choose.val.2)
    else .pair (.idx 0) (.idx 0))

/-- Theorem 8.9 (Flat dividing subwalls). The tag `true` precedes the p branch sets of a
labelled clique model. The tag `false` precedes the deleted vertices and the identifications of
the t subwalls. -/
def flatAnswer {u m : ℕ} {Γ : Graph (Fin u) (Fin m)} (H : Wall Γ r) (p t h : ℕ)
    (out : Value) :=
  (∃ B, Model Γ (clique p) B ∧ out = .pair (.bit true) (.vec p fun i ↦ setCode (B i))) ∨
  ∃ X W, flatFamily H p t h X W ∧ out = .pair (.bit false)
    (.pair (setCode X) (.vec t fun i ↦ wallCode (W i)))

/-- Theorem 8.9 (Flat dividing subwalls, Robertson and Seymour). For fixed p, t and h,
find a clique minor or t disjoint flat dividing subwalls after a small deletion. The cost is
polynomial in m+u+1 in Appendix A and O((u+1)(m+u+1)) steps on a random-access machine,
using only bits and polynomially bounded indices. The input identifies the wall of height h'. -/
theorem flatDividingSubwalls (p t h : ℕ) (hh : 2 ≤ h) (he : Even h) :
    ∃ (h' : ℕ) (q : Program) (code : List GraphRAM.Instruction) (c d e : ℕ),
      Even h' ∧ p^2+2 ≤ h' ∧
      ∀ {u m : ℕ} {Γ : Graph (Fin u) (Fin m)} (H : Wall Γ (h'+1)), fullWall H →
        graphRun q code c d e u m
          (.pair (graphCode Γ) (wallCode H)) (flatAnswer H p t h) := by
  sorry

/-- Theorem 8.10 (Rural divisions). List the vertices and edges of each flap. -/
def flapCode {u m : ℕ} (D : Flaps (Fin u) (Fin m)) : Value :=
  .vec D.count fun i ↦ .pair (setCode (D.verts i)) (setCode (D.edges i))

/-- Theorem 8.10 (Rural divisions, Robertson and Seymour). Given a flat compass and the
four corners in perimeter order, find a rural division in polynomially many Appendix A
operations and O((u+1)(m+u+1)) random-access steps on bits and polynomially bounded indices.
The graph supplied is the compass itself. -/
theorem ruralDivisions :
    ∃ (q : Program) (code : List GraphRAM.Instruction) (a d e : ℕ),
      ∀ {u m h : ℕ} {Γ : Graph (Fin u) (Fin m)}
      (H : Wall Γ (h+1)) (c : Fin 4 → Fin u), isCompass H → H.corners c →
      H.flat Set.univ → graphRun q code a d e u m
        (.pair (graphCode Γ) (.vec 4 fun i ↦ .idx (c i).val))
        (fun out ↦ ∃ D, rural Γ c D ∧ out = flapCode D) := by
  sorry

/-- Lemma 8.11 (Jordan curves and crosscuts). Both sides extend any boundary
homeomorphism. A polygonal crosscut splits a disk into the two specified disks. -/
theorem jordanCurvesAndCrosscuts :
    (∀ C, Curve C → (components Cᶜ).ncard = 2 ∧
      ∀ S ∈ components Cᶜ, frontier S = C ∧
        ∀ f : ↥C ≃ₜ ↥(Metric.sphere (0 : ℂ) 1),
        ∃ g : ↥(closure S) ≃ₜ ↥(Metric.closedBall (0 : ℂ) 1),
          ∀ x : C, ∃ hx : x.val ∈ closure S, (g ⟨x.val,hx⟩).val = (f x).val) ∧
    (∀ (D A B₁ B₂ : Set Sphere) (x y : Sphere), ClosedDisk D → x ≠ y →
      x ∈ frontier D → y ∈ frontier D → Arc A x y → Polygonal A →
      A \ {x,y} ⊆ interior D → Arc B₁ x y → Arc B₂ x y →
      B₁ ∪ B₂ = frontier D → B₁ ∩ B₂ = {x,y} →
      ∃ S₁ S₂, S₁ ≠ S₂ ∧ components (interior D \ A) = {S₁,S₂} ∧
        S₁ ∈ components (A ∪ B₁)ᶜ ∧ S₂ ∈ components (A ∪ B₂)ᶜ ∧
        ClosedDisk (closure S₁) ∧ ClosedDisk (closure S₂) ∧
        frontier (closure S₁) = A ∪ B₁ ∧ frontier (closure S₂) = A ∪ B₂ ∧
        closure S₁ ∪ closure S₂ = D ∧ closure S₁ ∩ closure S₂ = A) := by
  sorry

/-- Lemma 8.12 (Annuli). The closed annulus is a circle times a closed interval,
with the two boundary circles sent onto the two ends. -/
theorem annuli (D₁ D₂ : Set Sphere) (h₁ : ClosedDisk D₁) (h₂ : ClosedDisk D₂)
    (hd : Disjoint D₁ D₂) :
    ∃ f : ↥(annulus D₁ D₂) ≃ₜ (↥(Metric.sphere (0 : ℂ) 1) × unitInterval),
      f '' {x | x.val ∈ frontier D₁} = Set.univ ×ˢ {0} ∧
      f '' {x | x.val ∈ frontier D₂} = Set.univ ×ˢ {1} := by
  sorry

namespace ApexInput

variable {X : Type} {V : BinarySpace X} {p b α a t : ℕ} (D : ApexInput V b α r t)

/-- Theorem 8.14 (Finding a rural compass with an apex), Appendix D.7, Step 1.
Extend a test on F by zero on the wall and use the original labels in X. -/
def zeroExtend : Bits D.F →ₗ[ZMod 2] Bits X :=
  (read (ZMod 2) D.label.symm).comp (LinearMap.pi (Sum.elim (fun _ ↦ 0) LinearMap.proj))

/-- Theorem 8.14 (Finding a rural compass with an apex), Appendix D.7, Step 2.
A refined part Q has an odd charge iff the full support of P(T_Q) contains v₀.
Grounding removes v₀ from the vertices Q reads. Only subsquares containing a wall vertex
count. In the sparse case take a largest one avoiding all activity of parts with odd charges.
In the dense case keep S and require every such subsquare of side a to meet this activity. -/
def SquareChoice (A : PlaneWall.Central p b a) (sparse : Bool) : Prop :=
  let original := Subtype.val '' D.S.points
  let oddSites := ⋃ B ∈ {B ∈ PlaneWall.parts A.H A.T |
      A.H.vertex A.o ∈ PlaneWall.readsPart A.T A.P B}, PlaneWall.active A.H A.T A.P B ∅
  A.S ⊆ original ∧ A.n ≤ t ∧
    if sparse then
      a = α ∧ Disjoint A.S oddSites ∧
        ∀ k S, S ⊆ original → PlaneWall.Square r k S → S.Nonempty → Disjoint S oddSites → k ≤ A.n
    else
      A.S = original ∧ A.n = t ∧
        ∀ S ⊆ original, PlaneWall.Square r a S → S.Nonempty → (S ∩ oddSites).Nonempty

/-- Theorem 8.14 (Finding a rural compass with an apex), Appendix D.7, Steps 1–3.
The label map embeds the subedges of the subdivided wall and the extra coordinates into X.
After transporting along `ground : A.E = X` and `vertices : A.Vtx = D.U`, each `HEq`
is equality on the original labels. In particular the routes agree step by step,
and the readings agree on every test extended by zero on the wall. -/
structure RefinedBy (A : PlaneWall.Central p b a) (sparse : Bool) : Prop where
  ground : A.E = X
  space : HEq A.V V
  vertices : A.Vtx = D.U
  order : A.H.h = r
  omitted : A.H.omitted = (fun e : WallEdge r ↦ (e.val.1.val, e.val.2.val)) '' D.H.omitted
  original : ∀ u : Point r, HEq (A.H.vertex u.val) (D.H.vertex u)
  ends : ∀ e, HEq (A.G (cast ground.symm (D.label (.inl e))))
    (fun b : Bool ↦ if b then D.G.head e else D.G.tail e)
  routes : ∀ i : ↥(D.H.omittedᶜ),
    let l := (i.val.val.1.val, i.val.val.2.val)
    let path := D.H.route i
    A.H.length l = path.len ∧
      (∀ j : Fin (path.len + 1), HEq (A.H.atStep l j.val) (path.v j)) ∧
      ∀ j : Fin path.len, HEq (A.H.edge l j.val) (D.label (.inl (path.e j)))
  attached : HEq A.Att (D.W.map (read (ZMod 2) D.label.symm))
  tests : HEq A.T (D.R.T.map D.zeroExtend)
  readings : ∀ z : D.R.T,
    HEq (A.P (read (ZMod 2) (cast ground) (D.zeroExtend z.val))) (D.R.P z)
  grounded : A.o = D.v.val
  refines : ∀ B ∈ PlaneWall.parts A.H A.T, ∃ q ∈ D.Q,
    (cast ground) '' B ⊆ (fun j ↦ D.label (.inr j)) '' q
  square : D.SquareChoice A sparse

end ApexInput

/-- Theorem 8.14 (Finding a rural compass with an apex), Appendix D.7, Step 12.
Apply Theorem 8.9 with four subwalls of height h and prescribed host height r.
The same program and bounds work for every graph and supplied host of that height. -/
def FourSubwallHeight (p h r : ℕ) : Prop :=
  Even r ∧ p^2+2 ≤ r ∧
    ∃ (q : Program) (code : List GraphRAM.Instruction) (c d e : ℕ),
      ∀ {u m : ℕ} {Γ : Graph (Fin u) (Fin m)} (H : Wall Γ (r+1)), fullWall H →
        graphRun q code c d e u m
          (.pair (graphCode Γ) (wallCode H)) (flatAnswer H p 4 h)

open scoped PlaneWall in
/-- Theorem 8.14 (Finding a rural compass with an apex), Appendix D.7, Steps 1–3, 6–8 and 10–12.
Construct the standing data for (L) and Claims 1–10. One charge case and one locality
constant work on the subsequence. At index i, `RefinedBy.ground` identifies the coordinates
of A i with X (s i), so `RefinedBy.space` expresses equality with V (s i) by `HEq`.
The clique exclusion bound p′ and the host heights depend only on p and b, independently of α.
For either fixed polarity and each even h ≥ 2, eventually a host of order hHost h + 1
has four flat dividing subwalls of height h and a band meets at most one deleted vertex. -/
theorem apexPreparations (p b : ℕ) (hp : 5 ≤ p) (hb : 1 ≤ b) :
    ∃ (p' : ℕ) (hHost : ℕ → ℕ),
      (∀ h, 2 ≤ h → Even h → FourSubwallHeight p' h (hHost h)) ∧
      (∀ α : ℕ, 1 ≤ α → ∀ {X : ℕ → Type} [∀ i, Fintype (X i)] (V : ∀ i, BinarySpace (X i))
        (r t : ℕ → ℕ), Tendsto r atTop atTop → Tendsto t atTop atTop →
        (∀ i, excludes (V i) p ∧ excludes (dual (V i)) p) →
        ∀ D : ∀ i, ApexInput (V i) b α (r i) (t i),
        ∃ (s : ℕ → ℕ) (a : ℕ) (A : ℕ → PlaneWall.Central p b a) (sparse : Bool),
          α ≤ a ∧ StrictMono s ∧ Tendsto (fun i ↦ (A i).Hc.h) atTop atTop ∧
          -- The same wall of order r (s i) and grounded vertex are used in both cases.
          -- Only the sparse case permits shrinking the supplied square of side t (s i).
          ∀ i, (D (s i)).RefinedBy (A i) sparse) ∧
      (∀ a : ℕ, 1 ≤ a → ∀ᶠ h in atTop, ∀ A : PlaneWall.Central p b a, A.Hc.h = h →
        Nonempty (PlaneWall.Pieces A) ∧
        ∀ P : PlaneWall.Pieces A, Nonempty (PlaneWall.Supports P p')) ∧
      ∀ {a : ℕ} (A : ℕ → PlaneWall.Central p b a) (P : ∀ i, PlaneWall.Pieces (A i))
        (S : ∀ i, PlaneWall.Supports (P i) p'),
        ((∀ i, (P i).U = (A i).checkV) ∨ (∀ i, (P i).U = dual (A i).checkV)) →
        Tendsto (fun i ↦ (A i).Hc.h) atTop atTop →
        ∀ h : ℕ, 2 ≤ h → Even h → ∀ᶠ i in atTop,
          ∃ F : PlaneWall.FlatWalls (S i), F.h = h ∧ F.H'.h = hHost h + 1 := by
  sorry

/-- Theorem 8.14 (Finding a rural compass with an apex). Both Vᵢ and its dual exclude
the given clique minor. Suppose Vᵢ is within distance b of the specified attached-reading space,
with wall order and regular-square side tending to infinity. Pass to a subsequence with fixed
polarity, edit at cost at most b + 1 and compress devices with uniformly growing complement widths. An edit of
cost less than ν, depending only on p and b, then gives rural compasses with an apex on walls
of even heights tending to infinity. -/
theorem findingRuralCompassWithApex (p b : ℕ) (hp : 5 ≤ p) (hb : 1 ≤ b) :
    ∃ ν : ℕ, ∀ α : ℕ, 1 ≤ α → ∀ {X : ℕ → Type} [∀ i, Fintype (X i)] (V : ∀ i, BinarySpace (X i))
      (r t : ℕ → ℕ), Tendsto r atTop atTop → Tendsto t atTop atTop →
      (∀ i, excludes (V i) p ∧ excludes (dual (V i)) p) →
      (∀ i, nearWall (V i) b α (r i) (t i)) →
      ∃ (s : ℕ → ℕ) (polarity : Bool) (Y : ℕ → Type) (_ : ∀ i, Fintype (Y i))
        (V' : ∀ i, BinarySpace (X (s i))) (D : ∀ i, Compression (X (s i)) (Y i))
        (W V'' : ∀ i, BinarySpace (Y i)) (h : ℕ → ℕ),
        StrictMono s ∧ Tendsto h atTop atTop ∧ wideComplements V' D ∧
        ∀ i, dist (if polarity then dual (V (s i)) else V (s i)) (V' i) ≤ b + 1 ∧
          (D i).Realizes (V' i) (W i) ∧ dist (W i) (V'' i) < ν ∧ RuralCompass (V'' i) (h i) := by
  sorry

/-- Theorem 8.16 (Deep disk or apex grid). At height at least `80 * sStar + 260`, compression
gives `n ≥ nStar` and branch-width greater than w on each original device complement and
both compressed shores. As heights tend to infinity, compress every term on a tail so
that n and all these widths tend to infinity, uniformly over the devices. -/
theorem deepDiskOrApexGrid :
    (∀ w : ℕ,
      let nStar := 23 * (w + 1)
      let sStar := nStar * (5 * nStar + 38) + 14
      ∀ {X : Type} [Fintype X] (V : BinarySpace X) (h : ℕ),
        RuralCompass V h → 80 * sStar + 260 ≤ h →
        ∃ (Y : Type) (_ : Fintype Y) (D : Compression X Y) (W : BinarySpace Y)
          (inside : Set Y) (n : ℕ),
          nStar ≤ n ∧ (∀ j, w < branchWidth (proj V {e | D.tag e ≠ some j})) ∧
          D.Realizes V W ∧ (DeepDisk W inside n ∨ ApexGrid W inside n) ∧
          w < branchWidth (proj W inside) ∧ w < branchWidth (proj W insideᶜ)) ∧
    (∀ {X : ℕ → Type} [∀ i, Fintype (X i)] (V : ∀ i, BinarySpace (X i)) (h : ℕ → ℕ),
      (∀ i, RuralCompass (V i) (h i)) → Tendsto h atTop atTop →
      ∃ (N : ℕ) (Y : ℕ → Type) (_ : ∀ i, Fintype (Y i))
        (D : ∀ i, Compression (X (N + i)) (Y i)) (W : ∀ i, BinarySpace (Y i))
        (inside : ∀ i, Set (Y i)) (n : ℕ → ℕ),
        Tendsto n atTop atTop ∧ wideComplements (fun i ↦ V (N + i)) D ∧
        (∀ i, (D i).Realizes (V (N + i)) (W i) ∧
          (DeepDisk (W i) (inside i) (n i) ∨ ApexGrid (W i) (inside i) (n i))) ∧
        Tendsto (fun i ↦ branchWidth (proj (W i) (inside i))) atTop atTop ∧
        Tendsto (fun i ↦ branchWidth (proj (W i) (inside i)ᶜ)) atTop atTop) := by
  sorry

/-! ## Graphic amalgams across a disk

In Definition D.26 (Bordered charts), `UniqueMinor.NonzeroResponses` tests every nonempty
finite nonsingular square block, even when the ambient index sets are infinite. For each
output row, solve x A[I,J] = Yout[t,J]. Condition (9.1) requires x Yin[I,·] ≠ 0 for at least
one output row. `Bordered` expresses this condition and `BorderedBound` bounds the two border
sizes separately for the finite matrices of Theorem 9.1 (Bordered representations).

The prefix connectivity in `pathWidth` equals that in `UniqueMinor.pathWidth` by rank-nullity
for projection onto the complement. In `forbidden`, identify the two rows with `false` and
`true` and order the three columns of diagonal minus upper as 10, 01, 11. The same permutation
in each copy gives this form of `BinaryCharts.ForbiddenSequence`.

In Lemma 9.4 (Uniform alternative over bases), the column set is finite. The tests
`sparseOnUnits` and `laminarOnUnits` evaluate rows on supplied unit preimages. Each use in
`interpolation` and `uniform` has a separate coordinate basis hypothesis.
-/

/-- Theorem 9.1 (Bordered representations). In `BorderedBound h w`, the same `w` bounds the
path-width of the row space of `[Id | A]` whenever both border sizes are at most `h` and every
nonempty nonsingular square block has nonzero response. -/
theorem borderedRepresentations (h : ℕ) (hh : 1 ≤ h) : ∃ w, BorderedBound h w := by
  sorry

/-- Equation (9.1) (Bordered condition). Under the standing bordered hypothesis
of Theorem 9.1, every nonempty nonsingular square block has nonzero response.
Use the same index type for the two lists so that the inverse is a square matrix. -/
theorem borderedResponse [Fintype R] [Fintype C] [Fintype I] [Fintype J]
    (A : Matrix R C (ZMod 2)) (Yin : Matrix R I (ZMod 2)) (Yout : Matrix J C (ZMod 2))
    (hb : Bordered A Yin Yout) {L : Type} [Fintype L] [Nonempty L]
    (p : L ↪ R) (q : L ↪ C) (hinv : IsUnit (A.submatrix p q).det) :
    Yout.submatrix id q * (A.submatrix p q)⁻¹ * Yin.submatrix p id ≠ 0 := by
  sorry

/-- Corollary 9.2 (Unique minor partitions). If exactly one choice of contracted
elements gives the prescribed labelled minor, a linear order has every prefix
of connectivity at most w(h)+2h. V represents the binary matroid in rows. -/
theorem uniqueMinorPartitions (h w : ℕ) (_hh : 1 ≤ h) (hw : BorderedBound h w)
    [Fintype E] (V : BinarySpace E) (S : Set E) (hs : S.ncard ≤ h)
    (M' : Matroid S) (_hground : M'.E = Set.univ) (hu : ∃! C, givesMinor V S M' C) :
    ∃ e : E ≃ Fin (Fintype.card E), ∀ k : ℕ,
      let X := {i | (e i).val < k}
      finrank (ZMod 2) (proj V X) + finrank (ZMod 2) (proj V Xᶜ) - finrank (ZMod 2) V ≤
        w+2*h := by
  sorry

/-- Lemma 9.3 (Forbidden sequences and laminar supports). For every function h with
h(ρ) ≥ 2 there is a bound c. A binary matrix with at least one column has laminar distance
at most c if, for each ρ ≤ c, no matrix within rank ρ has a forbidden sequence of length h(ρ). -/
theorem forbiddenSequencesAndLaminarSupports (h : ℕ → ℕ) (hh : ∀ ρ, 2 ≤ h ρ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] (A : J → Bits I),
      (∀ ρ ≤ c, ∀ B, rowRank (A-B) Set.univ ≤ ρ → ¬ forbidden B (h ρ)) →
      lmdLE A Set.univ c := by
  sorry

/-- Lemma 9.4 (Uniform alternative over bases). The independent rows of 𝓡 admit a linear
extension H of 𝓡ᵢ ↦ Yᵢ. All extensions agree on the unit preimages in the row space,
so each basis D gives the chart 𝓡_D⁻¹Y. At a minimal violation of the sparse bound k,
the exchanged rows have rank at most φ(k). If any basis violates the bound, every starting
chart is within rank φ(k) of a violating chart under any matching fixing the common rows.
For cyclic columns, suppose each chart has sparse distance at most k after differencing
or laminar distance at most k. Then all differenced charts have sparse distance at most k
or all original charts have laminar distance at most k + φ(k) + 1. -/
theorem uniformAlternativeOverBases (k : ℕ) :
    ∃ φ : ℕ,
      (∀ {R J I : Type} [Fintype R] [Fintype J] [Fintype I]
        (𝓡 : Matrix R J (ZMod 2)) (Y : Matrix R I (ZMod 2)),
        LinearIndependent (ZMod 2) 𝓡.row →
        ∃ H : Bits J →ₗ[ZMod 2] Bits I, (∀ i, H (𝓡 i) = Y i) ∧
          interpolation (Submodule.span (ZMod 2) (Set.range 𝓡.row)) H k φ) ∧
      (∀ {R J : Type} [Fintype R] [Fintype J] {n : ℕ}
        (𝓡 : Matrix R J (ZMod 2)) (Y : Matrix R (Fin n) (ZMod 2)),
        LinearIndependent (ZMod 2) 𝓡.row →
        ∃ H : Bits J →ₗ[ZMod 2] Bits (Fin n), (∀ i, H (𝓡 i) = Y i) ∧
          uniform (Submodule.span (ZMod 2) (Set.range 𝓡.row)) H k φ) := by
  sorry

/-- Lemma 9.5 (From samples to the whole chart). Fix c. For sample sizes m+1 above or
equal to a common threshold, if every cyclically ordered sample of m+1 columns has sparse
difference cost at most c, the whole chart has sparse difference cost at most c′. If every
such sample satisfies the sparse or laminar alternative at cost c, the whole chart satisfies
that alternative at cost c′. Both bounds depend only on c. -/
theorem fromSamplesToWholeChart (c : ℕ) :
    ∃ m₀ c' : ℕ, ∀ {m n : ℕ}, m₀ ≤ m+1 → m+1 ≤ n+1 →
      ∀ {J : Type} [Fintype J] (P : J → Bits (Fin (n+1))),
      ((∀ p : Fin (m+1) ↪o Fin (n+1), sparseDiff (fun j ↦ P j ∘ p) c) → sparseDiff P c') ∧
      ((∀ p : Fin (m+1) ↪o Fin (n+1), alternative (fun j ↦ P j ∘ p) c) → alternative P c') := by
  sorry

/-- Lemma 9.6 (Dual grid). The 4(n+1) perimeter edges of a grid with n+2 vertices per side. -/
abbrev Rim (n : ℕ) := Fin (4*(n+1))

/-- Lemma 9.6 (Dual grid). Use the clockwise perimeter of Theorem 9.7(2), starting at the
top left with the second coordinate increasing downwards. -/
def rimEdge (i : Rim n) : GridEdge (n+1) :=
  DiskAmalgam.perimeter n i

/-- Lemma 9.6 (Dual grid). The incidence row of v, extended by the boundary parities. -/
def primalRow (π : F → Set (Rim n)) (v : GridPoint (n+1)) : Bits (GridEdge (n+1) ⊕ F) :=
  let G := grid (n+1)
  let entry := fun e ↦ if G.tail e = v ∨ G.head e = v then (1 : ZMod 2) else 0
  Sum.elim entry fun f ↦ ∑ i ∈ (π f).toFinset, entry (rimEdge i)

/-- Lemma 9.6 (Dual grid). One bounded face row gives Inc(H₀) on interior edges and Bd on the
perimeter. The original edge labels avoid a permutation of the columns. -/
def faceRow (F : Type) (p : GridPoint n) : Bits (GridEdge (n+1) ⊕ F) :=
  let sides : Set (GridEdge (n+1)) :=
    {.inl (p.1,p.2.castSucc), .inl (p.1,p.2.succ),
     .inr (p.1.castSucc,p.2), .inr (p.1.succ,p.2)}
  Sum.elim (fun e ↦ if e ∈ sides then 1 else 0) 0

/-- Lemma 9.6 (Dual grid). The row (0, χ_{π_f}, e_f) of the lower block. -/
def perimeterRow (π : F → Set (Rim n)) (f : F) : Bits (GridEdge (n+1) ⊕ F) :=
  Sum.elim (fun e ↦ if e ∈ rimEdge '' π f then 1 else 0) (fun j ↦ if j = f then 1 else 0)

/-- Lemma 9.6 (Dual grid). On the grid of side n+2, the dual of the extended
incidence row space is spanned by the bounded face rows and the rows (0, π_f, e_f). -/
theorem dualGrid [Fintype F] (π : F → Set (Rim n)) :
    dual (Submodule.span (ZMod 2) (Set.range (primalRow π))) =
      Submodule.span (ZMod 2) (Set.range (faceRow (n := n) F) ∪ Set.range (perimeterRow π)) := by
  sorry

/-- Theorem 9.7(1) (Boundary tests). For a graph of a map on finite sets, spd*(S) ≤ k
means that for every physical coordinate basis, the outputs of its unit preimages admit
corrections from one common space of dimension at most k for that basis. Each corrected
output has weight at most two. -/
def starBound (S : BinarySpace (E ⊕ O)) (k : ℕ) :=
  GraphicReadouts.CorrectionBound S k

/-- Theorem 9.7(2) (Boundary tests). The grid gradient takes the head potential minus
the tail potential along each horizontal and vertical edge. -/
def differences (a : Bits (GridPoint n)) : Bits (GridEdge n) :=
  (grid n).gradient (ZMod 2) a

/-- Theorem 9.7(2) (Boundary tests). The readings Pu of perimeter differences and all grid
gradients. -/
def perimeterReadings (P : J → Bits (Rim n)) (a : Bits (GridPoint (n+1))) :
    Bits (J ⊕ GridEdge (n+1)) :=
  let g := differences a
  Sum.elim (fun j ↦ P j ⬝ᵥ (g ∘ rimEdge)) g

/-- Theorem 9.7(3) (Boundary tests). Ground the apex, so the top potentials are the spoke
differences. Record Mx, the spokes and the grid edges. -/
def apexReadings (M : J → Bits (Fin (n+1))) (a : Bits (GridPoint n)) :
    Bits (J ⊕ Fin (n+1) ⊕ GridEdge n) :=
  let x := fun i ↦ a (i,0)
  Sum.elim (fun j ↦ M j ⬝ᵥ x) (Sum.elim x (differences a))

/-- Theorem 9.7 (Boundary tests). The gradient space augmented by the readings has layer
number at most k. Every ordered partition has at most k nonregular layers. -/
def layerBound {X : Type} (f : X → Bits E) (k : ℕ) :=
  ∃ V : BinarySpace E, (∀ z, z ∈ V ↔ ∃ x, f x = z) ∧ layers V ≤ k

/-- Theorem 9.7 (Boundary tests). For graphs of maps with even outputs, t ≤ 3 spd* and
spd* ≤ 4 t. Bounded t gives an even pair-generating repair of an even relation, and
bounded spd* gives an even map sending elementary vectors to weight at most two.
On a grid of side at least two, suppose the gradient space together with the readings has
layer number at most k, so each ordered partition has at most k nonregular layers.
Then perimeter readings P give bounded
sparse distance of the cyclic differences of P or bounded laminar distance of P.
Apex readings M give bounded sparse distance of M itself. The bounds depend only on k. -/
theorem boundaryTests :
    (∃ b₀ b₁ : ℕ → ℕ, ∀ {E O : Type} [Fintype E] [Fintype O],
      (∀ (T : BinarySpace E) (P : Bits E →ₗ[ZMod 2] Bits O),
        let S := display T P
        evenOutputs S →
          (∀ a, starBound S a → GraphicReadouts.t S ≤ 3*a) ∧
          (∀ t, GraphicReadouts.t S ≤ t → starBound S (4*t)) ∧
          (∀ a, starBound S a → ∃ T' P', PairMap T' P' ∧ dist S (display T' P') ≤ b₁ a)) ∧
      (∀ (S : BinarySpace (E ⊕ O)) t₀, evenOutputs S → GraphicReadouts.t S ≤ t₀ → admitsError S (b₀ t₀))) ∧
    (∀ k : ℕ, ∃ c₂ : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (P : J → Bits (Rim n)),
      -- The cyclic index in alternative has one more element than its parameter, here 4(n+1).
      layerBound (perimeterReadings P) k → alternative (n := 4*n+3) P c₂) ∧
    (∀ k : ℕ, ∃ c₃ : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (M : J → Bits (Fin (n+1))),
      2 ≤ n+1 → layerBound (apexReadings M) k → spdLE M Set.univ c₃) := by
  sorry

/-- Lemma 9.8 (Cylindrical grids). The cycles separate the two circles and are ordered from
outer to inner by the sides containing the inner circle. -/
def nestedCycles (L : Drawing G) (D₁ D₂ : Set Sphere) (k : ℕ) :=
  ∃ C : Fin k → Cycle G, nestedCycleFamily L D₁ D₂ C

/-- Lemma 9.8 (Cylindrical grids). There are d+1 disjoint paths between the circles and enough
nested cycles for t+1 rings. -/
def crossing {d : ℕ} (L : Drawing G) (D₁ D₂ : Set Sphere) (o : Fin (d+1) → U) (t : ℕ) :=
  inAnnulus L D₁ D₂ ∧ Circular (frontier D₁) (L.atV ∘ o) ∧
  (∃ P : Fin (d+1) → Path G, disjointPaths o (L.atV ⁻¹' frontier D₂) P) ∧
  nestedCycles L D₁ D₂ ((d+1+2)*(t+1))

/-- Lemma 9.8 (Cylindrical grids). The Cartesian product of a cycle and a path. -/
def cylinder (d t : ℕ) : Graph (Fin (d+1) × Fin (t+1))
    ((Fin (d+1) × Fin (t+1)) ⊕ (Fin (d+1) × Fin t)) :=
  ⟨Sum.elim id (fun x ↦ (x.1,x.2.castSucc)),
   Sum.elim (fun x ↦ (next d x.1,x.2)) (fun x ↦ (x.1,x.2.succ))⟩

/-- Lemma 9.8 (Cylindrical grids). The initial gradient space with the exterior equations on w.
-/
def cylinderSpace {d : ℕ} [Fintype F] (G : Graph U E) (o : Fin (d+1) → U)
    (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (d+1)) (ZMod 2))
    (V : BinarySpace (E ⊕ F)) :=
  ∀ x, x ∈ V ↔ ∃ a, read (ZMod 2) Sum.inl x = G.gradient (ZMod 2) a ∧
    R.mulVec (read (ZMod 2) Sum.inr x) = H.mulVec (gaps d (a ∘ o))

/-- Lemma 9.8 (Cylindrical grids). Write the paper's p as a+1. The 4(a+1) gaps selected by J
index the perimeter in cyclic order on a grid with a+2 vertices per side. The proof pins w
off the basis and projects onto the basis columns indexed by I and the grid edges. -/
def gridMinor {d a : ℕ} [Fintype I] [Fintype F] [Fintype E] (V : BinarySpace (E ⊕ F))
    (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (d+1)) (ZMod 2))
    (b : I ↪ F) (J : Rim a ↪o Fin (d+1)) :=
  let P := ((R.submatrix id b)⁻¹ * H).submatrix id J
  ∃ W : BinarySpace (I ⊕ GridEdge (a+1)),
    (∀ x, x ∈ W ↔ ∃ a', perimeterReadings P.row a' = x) ∧
    ∃ (Y : Set (E ⊕ F)) (f : I ⊕ GridEdge (a+1) ↪ ↥(Yᶜ)),
      (∀ i, (f (.inl i)).val = .inr (b i)) ∧
      (∀ e, (f (.inr e)).val ∈ Set.range Sum.inl) ∧
      (sect V Yᶜ).map (read (ZMod 2) f) = W

/-- Lemma 9.8 (Cylindrical grids). From d+1 disjoint paths and at least (d+3)(t+1)
disjoint nested separating cycles, obtain a rooted cylindrical minor with t+1 rings in the
given cyclic order. These are the paper’s path and ring counts shifted by one. With t+1 = p+1 the chosen
4p gaps yield the stated square-grid reading minor. Here p is written a+1. -/
theorem cylindricalGrids [Fintype U] [Fintype E] (d t : ℕ) (hd : 3 ≤ d+1)
    (L : Drawing G) (D₁ D₂ : Set Sphere) (o : Fin (d+1) → U) (hc : crossing L D₁ D₂ o t) :
    (∃ B, Model G (cylinder d t) B ∧ ∀ i, o i ∈ B (i,0)) ∧
    (∀ a : ℕ, 3 ≤ a+1 → 4*(a+1) ≤ d+1 → t = a+1 →
      ∀ {I F : Type} [Fintype I] [Fintype F] (R : Matrix I F (ZMod 2))
        (H : Matrix I (Fin (d+1)) (ZMod 2)), LinearIndependent (ZMod 2) R.row →
      ∀ (b : I ↪ F), IsUnit (R.submatrix id b).det → ∀ (J : Rim a ↪o Fin (d+1))
        (V : BinarySpace (E ⊕ F)), cylinderSpace G o R H V → gridMinor V R H b J) := by
  sorry

/-- Proposition 9.9 (Transport of tests). For a full-row-rank system, the sparse or
laminar test at every basis gives bounded vertex or gap error. For explicit readings,
vertex error bounds sparse distance after differencing and gap error bounds laminar
distance. Annular transport, zero pins and projections of physical elements preserve
each error bound. After filling a disk with at least two listed vertices, gap error b
puts V within b of a graphic amalgam and vertex error b does the same for its dual. -/
theorem transportOfTests :
    ((∀ c : ℕ, ∃ b₂ : ℕ, ∀ {I F : Type} [Fintype I] [Fintype F] {n : ℕ}
       (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (n+1)) (ZMod 2)),
       LinearIndependent (ZMod 2) R.row → testsAtBases R H c →
       error .vertex (equations R H) b₂ ∨ error .gap (equations R H) b₂) ∧
     (∀ b : ℕ, ∃ c : ℕ, ∀ {F : Type} [Fintype F] {n : ℕ}
       (P : Matrix F (Fin (n+1)) (ZMod 2)),
       (error .vertex (equations (1 : Matrix F F (ZMod 2)) P) b → sparseDiff P.row c) ∧
       (error .gap (equations (1 : Matrix F F (ZMod 2)) P) b → lmdLE P.row Set.univ c))) ∧
    (∀ {I F : Type} [Fintype I] [Fintype F] {n : ℕ}
       (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (n+1)) (ZMod 2)),
       LinearIndependent (ZMod 2) R.row →
       let Q := equations R H
       ∀ kind b, preservesPins kind Q b ∧
         ∀ {U E : Type} [Fintype U] [Fintype E] {G : Graph U E} {m : ℕ}
           (L : Drawing G) (outer : Fin (n+1) → U) (inner : Fin (m+1) → U),
           transportDrawing L outer inner →
           let Q' := transport Q G outer inner
           (error kind Q b → error kind Q' b) ∧ preservesPins kind Q' b) ∧
    (∀ {I F U E : Type} [Fintype I] [Fintype F] [Fintype U] [Fintype E]
       {G : Graph U E} {n : ℕ} (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (n+1)) (ZMod 2)),
       LinearIndependent (ZMod 2) R.row → 2 ≤ n+1 →
       ∀ (L : Drawing G) (v : Fin (n+1) → U), diskDrawing L v →
       ∀ (V : BinarySpace (F ⊕ E)), fillDisk (equations R H) G v V → ∀ b,
         (error .gap (equations R H) b → nearAmalgam V (Set.range Sum.inl) b) ∧
         (error .vertex (equations R H) b → nearAmalgam (dual V) (Set.range Sum.inl) b)) := by
  sorry

/-- Theorem 9.10 (Graphic amalgam at a deep disk or an apex grid). With bounded
layer number and sufficient depth the dual is near an amalgam across the inside
and outside, with the primal alternative allowed for a deep disk only. -/
theorem graphicAmalgamAtDeepDiskOrApexGrid (k : ℕ) :
    ∃ n₀ b : ℕ, ∀ n ≥ n₀, ∀ {E : Type} [Fintype E] (V : BinarySpace E) (inside : Set E),
      layers V ≤ k →
      (DeepDisk V inside n → nearAmalgam (dual V) inside b ∨ nearAmalgam V inside b) ∧
      (ApexGrid V inside n → nearAmalgam (dual V) inside b) := by
  sorry

end GroupOptimization.DeltaModularIP.Disk
