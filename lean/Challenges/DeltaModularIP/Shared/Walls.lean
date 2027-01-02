module

public import Challenges.DeltaModularIP.BinaryStructure

/-!
# Oriented graphs, walls, attached readings and regular patches
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

/-- Section 8.1. A multigraph on U with edge set E. -/
structure Graph (U E : Type) where
  tail : E → U
  head : E → U

/-- Section 8.1. A step can be traversed in either direction. -/
def Graph.joins (G : Graph U E) (e : E) (x y : U) : Prop :=
  (G.tail e = x ∧ G.head e = y) ∨ (G.tail e = y ∧ G.head e = x)

/-- Section 8.1. The gradient of a potential takes head minus tail on every edge. -/
def Graph.gradient (G : Graph U E) (K : Type) [Field K] : (U → K) →ₗ[K] (E → K) :=
  read K G.head - read K G.tail

/-- Section 8. A graph carries its binary cut space. -/
def Graph.cut (G : Graph U E) := LinearMap.range (G.gradient (ZMod 2))

/-- Section 8.1. The two orders of the ends of each edge give all orientations. -/
def Graph.orient (G : Graph U E) (rev : E → Bool) : Graph U E :=
  ⟨fun e ↦ if rev e then G.head e else G.tail e,
   fun e ↦ if rev e then G.tail e else G.head e⟩

/-- Section 8.1. A path follows distinct vertices in the indicated order. -/
structure Path (G : Graph U E) where
  len : ℕ
  v : Fin (len + 1) ↪ U
  e : Fin len ↪ E
  step : ∀ i, G.joins (e i) (v i.castSucc) (v i.succ)

/-- Section 8.1. A wall path has two specified ends. -/
def Path.between {G : Graph U E} (P : Path G) (x y : U) :=
  P.v 0 = x ∧ P.v (Fin.last _) = y

/-- Section 8.1. Vertices strictly between the ends. -/
def Path.internal {G : Graph U E} (P : Path G) : Set U :=
  Set.range P.v \ {P.v 0, P.v (Fin.last _)}

/-- Section 8.1. Reachability using only the given vertices and edges. -/
def Graph.reaches (G : Graph U E) (S : Set U) (A : Set E) (x y : U) :=
  x ∈ S ∧ y ∈ S ∧ Relation.ReflTransGen
    (fun u v ↦ u ∈ S ∧ v ∈ S ∧ ∃ e ∈ A, G.joins e u v) x y

/-- Section 8.1. A connected vertex set is nonempty. -/
def Graph.connected (G : Graph U E) (S : Set U) (A : Set E) :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, G.reaches S A x y

/-- Section 8.1. One-based coordinates of the elementary wall after deleting
the two leaves. The top leaf changes ends with the parity of the order. -/
abbrev Point (r : ℕ) := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ 2*r ∧ 1 ≤ p.2 ∧ p.2 ≤ r ∧
  p ≠ (1,1) ∧ p ≠ (if Even r then 1 else 2*r, r)}

/-- Section 8.1. Elementary wall edges in increasing coordinate order. -/
abbrev WallEdge (r : ℕ) := {e : Point r × Point r //
  let x := e.1.val
  let y := e.2.val
  y = (x.1+1,x.2) ∨ (y = (x.1,x.2+1) ∧ Odd (x.1+x.2))}

/-- Section 8.1 and Theorem 8.14 (Finding a rural compass with an apex). A subdivision in a graph,
retaining all
original vertices even when whole elementary paths are omitted. -/
structure Wall (G : Graph U E) (r : ℕ) where
  order : 2 ≤ r
  vertex : Point r ↪ U
  omitted : Set (WallEdge r)
  route : ↥(omittedᶜ) → Path G
  ends : ∀ e, (route e).between (vertex e.val.val.1) (vertex e.val.val.2)
  fresh : ∀ e, Disjoint (route e).internal (Set.range vertex)
  apart : Pairwise fun e f ↦ Disjoint (route e).internal (route f).internal
  separate : Pairwise fun e f ↦ Disjoint (Set.range (route e).e) (Set.range (route f).e)

variable {G : Graph U E}

/-- Section 8.1. Wall vertices and subdivision vertices. -/
def Wall.vertices (H : Wall G r) := Set.range H.vertex ∪ ⋃ e, (H.route e).internal

/-- Section 8.1. The steps of the subdivision. -/
def Wall.steps (H : Wall G r) := ⋃ e, Set.range (H.route e).e

/-- Section 8.1. The graph itself is the connected subdivision. -/
def Wall.whole (H : Wall G r) :=
  H.vertices = Set.univ ∧ H.steps = Set.univ ∧ G.connected Set.univ Set.univ

/-- Section 8.1. Each step points along its increasing wall path. -/
def Wall.forward (H : Wall G r) :=
  ∀ e i, G.tail ((H.route e).e i) = (H.route e).v i.castSucc

/-- Section 8.1. Ownership includes the vertex itself and the interiors of outgoing paths. -/
def Wall.owns (H : Wall G r) (p : Point r) (u : U) :=
  u = H.vertex p ∨ ∃ e : ↥(H.omittedᶜ), e.val.val.1 = p ∧ u ∈ (H.route e).internal

/-- Section 8.1. Maximum-norm distance of two wall vertices. -/
def wallDist (x y : Point r) :=
  max (Nat.dist x.val.1 y.val.1) (Nat.dist x.val.2 y.val.2)

/-- Section 8.1. A box of radius r/d about (r,r/2), with denominators cleared. -/
def central (r d : ℕ) : Set (Point r) :=
  {p | d * Nat.dist p.val.1 r ≤ r ∧ d * Nat.dist (2*p.val.2) r ≤ 2*r}

/-- Section 8.1. A square in consecutive rows and columns. -/
structure Square (r : ℕ) where
  x : ℕ
  y : ℕ
  side : ℕ
  positive : 1 ≤ side
  fits : 1 ≤ x ∧ x + side ≤ 2*r+1 ∧ 1 ≤ y ∧ y + side ≤ r+1

/-- Section 8.1. The wall vertices in the square. -/
def Square.points (S : Square r) : Set (Point r) :=
  {p | S.x ≤ p.val.1 ∧ p.val.1 < S.x+S.side ∧ S.y ≤ p.val.2 ∧ p.val.2 < S.y+S.side}

/-- Definition 8.1 (Attached readings). The linear map P has zero-sum values. -/
structure Readings (K U F : Type) [Field K] [Fintype U] where
  T : Submodule K (F → K)
  P : T →ₗ[K] (U → K)
  zeroSum : ∀ z, ∑ v, P z v = 0

/-- Definition 8.1 (Attached readings). The edge values x are the gradient of a potential
a, and the remaining values w pair with each z in T as a pairs with its reading. -/
abbrev ReadingEquations [Fintype U] [Fintype F] (G : Graph U E) (T : Submodule K (F → K))
    (P : T →ₗ[K] (U → K)) (x : E → K) (w : F → K) : Prop :=
  ∃ a, x = G.gradient K a ∧ ∀ z : T, w ⬝ᵥ z.val = a ⬝ᵥ P z

/-- Definition 8.1 (Attached readings). Restriction to any part, extended by zero,
preserves the space T. -/
abbrev ClosedOnParts (T : Submodule K (F → K)) (Q : Set (Set F)) : Prop :=
  ∀ q ∈ Q, ∀ z ∈ T, q.indicator z ∈ T

/-- Definition 8.1 (Attached readings). On the connected oriented graph G, V consists of
the pairs (∇a, w) with w · z = a · P z for every z ∈ T. The zero-sum condition in `Readings`
makes these equations independent of adding a constant to the potential a. -/
def Attached [Fintype U] [Fintype F] (G : Graph U E) (A : Readings K U F)
    (V : Submodule K (E ⊕ F → K)) :=
  G.connected Set.univ Set.univ ∧
    ∀ x, x ∈ V ↔ ReadingEquations G A.T A.P (read K Sum.inl x) (read K Sum.inr x)

/-- Definition 8.1 (Attached readings). A part decomposition partitions F into nonempty
parts q so that T is the direct sum of the subspaces T_q supported on the parts. For finite F
this is equivalent to requiring that each restriction to q, extended by zero, belongs to T. -/
def Parts (T : Submodule K (F → K)) (Q : Set (Set F)) :=
  (∀ q ∈ Q, q.Nonempty) ∧ (∀ i, ∃! q, q ∈ Q ∧ i ∈ q) ∧
    ClosedOnParts T Q

/-- Definition 8.1 (Attached readings). A wall vertex is active on q if it owns a
vertex in the support of P(T_q). Take Z empty for the definition. When ignoring Z, omit only
the vertices in Z from the support, keeping any other vertices with the same owner. -/
def active (H : Wall G r) {T : Submodule K (F → K)} (P : T →ₗ[K] (U → K))
    (q : Set F) (Z : Set U) : Set (Point r) :=
  {p | ∃ u ∉ Z, H.owns p u ∧ ∃ z : T, support z.val ⊆ q ∧ P z u ≠ 0}

/-- Section 8.2. Here n counts unit squares per side, giving n + 1 vertices per side. -/
abbrev GridPoint := GridVertex

/-- Section 8.2. The grid with n unit squares and n + 1 vertices per side, oriented
along increasing coordinates. This is the paper's grid of side n + 1. -/
def grid (n : ℕ) : Graph (GridPoint n) (GridEdge n) :=
  ⟨Sum.elim (fun p ↦ (p.1.castSucc,p.2)) (fun p ↦ (p.1,p.2.castSucc)),
   Sum.elim (fun p ↦ (p.1.succ,p.2)) (fun p ↦ (p.1,p.2.succ))⟩

/-- Section 8.4. Successor with wraparound on a nonempty cyclic list. -/
def next (n : ℕ) : Fin (n+1) → Fin (n+1) := Fin.lastCases 0 (fun i ↦ i.succ)

/-- Lemma 8.4 (Sparse readings at separated vertices). All signed ratios from all one-dimensional
coordinate minors. -/
def ratios (V : Submodule K (E → K)) : Set K :=
  {c | ∃ (m : ℕ) (W : Submodule K (Fin m → K)), CoordinateMinor V W ∧ finrank K W = 1 ∧
    ∃ x ∈ W, ∃ i j, x j ≠ 0 ∧ (c = x i / x j ∨ c = -(x i / x j))}

end GroupOptimization.DeltaModularIP.Disk

namespace GroupOptimization.DeltaModularIP.RegularPatches

open Function Matrix
open scoped Classical

variable {U E F I 𝕜 : Type} [Field 𝕜] {n r ν : ℕ}

/-- Definition 8.1 (Attached readings) and Lemma D.3 (Readings under pins). Parallel edges have
distinct labels. Their orientations
determine gradient signs, and `Attached` requires connectivity of the underlying undirected graph.
-/
abbrev OrientedGraph := Disk.Graph

/-- Section 7. The underlying simple graph, for connectivity and adjacency. -/
def OrientedGraph.graph (H : OrientedGraph U E) : SimpleGraph U :=
  .fromRel fun u v ↦ ∃ e, H.tail e = u ∧ H.head e = v

/-- Section 7. An orientation of edges given by pairs. A true bit reverses the pair. -/
def orient (edges : Set (U × U)) (reverse : edges → Bool) : OrientedGraph U edges :=
  ⟨fun e ↦ if reverse e then e.val.2 else e.val.1,
   fun e ↦ if reverse e then e.val.1 else e.val.2⟩

/-- Section 7. The gradient reads the head potential minus the tail potential. -/
def gradient (𝕜 : Type) [Field 𝕜] (H : OrientedGraph U E) : (U → 𝕜) →ₗ[𝕜] (E → 𝕜) :=
  H.gradient 𝕜

/-- Sections 7 and 8. One pair per unordered edge of the clique on p vertices. -/
def cliqueEdges (p : ℕ) : Set (Fin p × Fin p) := {e | e.1 < e.2}

/-- Lemma 8.4 (Sparse readings at separated vertices) and Lemma D.7 (Rational minors).
A gradient minor of a clique, up to relabeling. In characteristic
two over the prime field this is precisely an M(Kₚ)-minor. -/
def HasCliqueMinor (L : Submodule 𝕜 (E → 𝕜)) (p : ℕ) : Prop :=
  ∃ rev, CoordinateMinor L (LinearMap.range (gradient 𝕜 (orient (cliqueEdges p) rev)))

/-- Section 7. The points of an m by n rectangle. Fin indices start at zero. -/
abbrev Point (m n : ℕ) := Fin m × Fin n

/-- Sections 7 and 8. The point in the one-based coordinates of the paper. -/
def coords {m : ℕ} (u : Point m n) : ℕ × ℕ := (u.1.val + 1, u.2.val + 1)

/-- Section 7. The horizontal and vertical grid edges, listed in increasing direction. -/
def gridSteps (m n : ℕ) : Set (Point m n × Point m n) :=
  {e | (e.1.1.val + 1 = e.2.1.val ∧ e.1.2 = e.2.2) ∨
       (e.1.1 = e.2.1 ∧ e.1.2.val + 1 = e.2.2.val)}

/-- Section 7. Vertices of the square grid on [n]². -/
abbrev Grid (n : ℕ) := Point n n

/-- Section 7. One coordinate for each edge of the square grid. -/
abbrev GridEdge (n : ℕ) := ↥(gridSteps n n)

/-- Section 7. The square grid with its undirected adjacency. -/
def grid (n : ℕ) : SimpleGraph (Grid n) := (orient (gridSteps n n) (fun _ ↦ false)).graph

/-- Section 7. The two leaves deleted from the rectangle are the bottom left corner
and the top corner determined by the parity of the wall order. -/
def wallPoints (r : ℕ) : Set (Point (2 * r) r) :=
  {u | coords u ≠ (1, 1) ∧ coords u ≠ (if r % 2 = 0 then 1 else 2 * r, r)}

/-- Sections 7 and 8. The original vertices of a wall of order r. -/
abbrev WallVertex (r : ℕ) := ↥(wallPoints r)

/-- Section 7. The elementary wall retains exactly the vertical edges with odd lower sum. -/
def wallEdges (r : ℕ) : Set (WallVertex r × WallVertex r) :=
  {e | (e.1.val, e.2.val) ∈ gridSteps (2 * r) r ∧
    (e.1.val.1 = e.2.val.1 → Odd ((coords e.1.val).1 + (coords e.1.val).2))}

/-- Section 7. Each wall edge indexes one subdivided path. -/
abbrev WallEdge (r : ℕ) := ↥(wallEdges r)

/-- Section 7. The elementary wall oriented toward increasing coordinates. -/
def wall (r : ℕ) := orient (wallEdges r) (fun _ ↦ false)

/-- Section 7. The number d e of new internal vertices specifies a path of length d e + 1.
Its internal vertices are numbered in path order starting at zero. -/
abbrev Vertex (d : WallEdge r → ℕ) := WallVertex r ⊕ (Σ e, Fin (d e))

/-- Section 8. A step is specified by its path and its index starting at zero. -/
abbrev Step (d : WallEdge r → ℕ) := Σ e, Fin (d e + 1)

/-- Section 8. Each step of the subdivided wall runs in the direction of its wall edge.
Step j ends at internal vertex j unless it is the last step. -/
def subdivision (d : WallEdge r → ℕ) : OrientedGraph (Vertex d) (Step d) where
  tail e := Fin.cases (.inl ((wall r).tail e.1)) (fun j ↦ .inr ⟨e.1, j⟩) e.2
  head e := Fin.lastCases (.inl ((wall r).head e.1)) (fun j ↦ .inr ⟨e.1, j⟩) e.2

/-- Section 8. A wall vertex owns itself and the internal vertices of every outgoing path. -/
def owner (d : WallEdge r → ℕ) : Vertex d → WallVertex r :=
  Sum.elim id fun p ↦ (wall r).tail p.1

/-- Section 8. Maximum-norm distance in the plane of a wall or grid. -/
def boxDist (u v : ℕ × ℕ) : ℕ := max (Nat.dist u.1 v.1) (Nat.dist u.2 v.2)

/-- Section 8. Maximum-norm distance between wall vertices. -/
def wallDist (u v : WallVertex r) := boxDist (coords u.val) (coords v.val)

/-- Definition 8.1 (Attached readings). The oriented graph is connected, P has
zero-sum values and the equations test the output w against every element of T. -/
def Attached [Fintype U] [Fintype F] (H : OrientedGraph U E) (T : Submodule 𝕜 (F → 𝕜))
    (P : T →ₗ[𝕜] (U → 𝕜)) (V : Submodule 𝕜 (E ⊕ F → 𝕜)) : Prop :=
  H.graph.Connected ∧ (∀ z : T, ∑ u, P z u = 0) ∧
    ∀ x w, Sum.elim x w ∈ V ↔ Disk.ReadingEquations H T P x w

/-- Definition 8.1 (Attached readings). For finite F, a partition splits T as a direct sum
precisely when
every vector of T still belongs to T after zeroing the positions outside any one part. -/
def PartDecomposition (T : Submodule 𝕜 (F → 𝕜)) (parts : Set (Set F)) : Prop :=
  Setoid.IsPartition parts ∧ Disk.ClosedOnParts T parts

/-- Definition 8.1 (Attached readings) and Lemma D.3(3) (Readings under pins). Send (x,z) to
(z,−∇ᵀx) in chart coordinates. -/
def ψ [Fintype U] [Fintype E] (H : OrientedGraph U E) (y : E ⊕ F → 𝕜) : F ⊕ U → 𝕜 :=
  Sum.elim (y ∘ Sum.inr) (-((LinearMap.toMatrix' (gradient 𝕜 H)).transpose *ᵥ (y ∘ Sum.inl)))

/-- Lemma 8.3 (Connected sets at marked clusters). Grid distances use the maximum norm,
independently of adjacency. -/
def gridDist (u v : Grid n) := boxDist (coords u) (coords v)

/-- Lemma 8.3 (Connected sets at marked clusters) and Section D.2. Distance to the perimeter of the
grid. -/
def depth (u : Grid n) : ℕ :=
  min (min u.1.val u.2.val) (min (n - (u.1.val + 1)) (n - (u.2.val + 1)))

/-- Lemma 8.4 (Sparse readings at separated vertices). X_N consists of the gradient of a potential
together with its readings N a. -/
def X [Fintype U] (H : OrientedGraph U E) (N : Matrix I U 𝕜) :
    Submodule 𝕜 (E ⊕ I → 𝕜) :=
  LinearMap.range ((LinearEquiv.sumArrowLequivProdArrow E I 𝕜 𝕜).symm.toLinearMap.comp
    ((gradient 𝕜 H).prod N.mulVecLin))

/-- Lemma 8.4 (Sparse readings at separated vertices) and Lemma D.7 (Rational minors).
Both signs of every coordinate ratio in every one-dimensional
minor. Number its surviving coordinates by Fin m. The nonzero denominator ensures that
x spans a line. -/
def ratios (L : Submodule 𝕜 (E → 𝕜)) : Set 𝕜 :=
  {q | ∃ (m : ℕ) (x : Fin m → 𝕜) (i j : Fin m), x j ≠ 0 ∧
    CoordinateMinor L (𝕜 ∙ x) ∧ (q = x i / x j ∨ q = -(x i / x j))}

/-- Lemma D.2 (Switching sites). An edge of G joins the two sets. -/
abbrev Joined (G : SimpleGraph U) (S T : Set U) : Prop := Cliques.Adjacent G S T

/-- Lemma D.3(1) (Readings under pins). The coordinate basis B identifies T with all vectors on B.
-/
abbrev CoordinateBasis (T : Submodule 𝕜 (F → 𝕜)) (B : Set F) : Prop :=
  IsCoordinateBasis T B

/-- Lemma D.3(1) (Readings under pins). The rows zᵢ restrict on B to the corresponding unit
vectors. -/
def UnitPreimages {T : Submodule 𝕜 (F → 𝕜)} {B : Set F} (z : B → T) : Prop :=
  ∀ i j : B, (z i).val j = if i = j then 1 else 0

/-- Lemma 8.4 (Sparse readings at separated vertices), specialized to Section D.5.
Over 𝔽₂ the ratio hypothesis with ω = 2 is automatic. Let Π be the separated set.
If all of Π has depth at least cSep, adding a matrix of rank at most k to A[·, Π]
leaves at most one nonzero entry per row. For any partition Π = S ⊔ S′ with S
at depth at least cSep, a correction of rank at most k leaves no row meeting both sides. -/
def BinarySparseConstants (p b cSep k : ℕ) : Prop :=
  1 ≤ cSep ∧ 1 ≤ k ∧
  ∀ (n : ℕ), 2 ≤ n → ∀ (rev : GridEdge n → Bool) (I : Type) [Fintype I]
    (A : Matrix I (Grid n) (ZMod 2)), (∀ i, ∑ u, A i u = 0) →
    (∃ V, dist (X (orient (gridSteps n n) rev) A) V ≤ b ∧ ¬ HasCliqueMinor V p) →
    ∀ «Π» : Set (Grid n), «Π».Pairwise (fun u v ↦ cSep ≤ gridDist u v) →
      ((∀ v ∈ «Π», cSep ≤ depth v) →
        ∃ B : Matrix I «Π» (ZMod 2), B.rank ≤ k ∧
          ∀ i, {v : «Π» | A i v + B i v ≠ 0}.ncard ≤ 1) ∧
      (∀ S : Set «Π», (∀ v ∈ S, cSep ≤ depth v.val) →
        ∃ B : Matrix I «Π» (ZMod 2), B.rank ≤ k ∧
          ∀ i, (∀ v ∈ S, A i v + B i v = 0) ∨ (∀ v ∉ S, A i v + B i v = 0))

end GroupOptimization.DeltaModularIP.RegularPatches
