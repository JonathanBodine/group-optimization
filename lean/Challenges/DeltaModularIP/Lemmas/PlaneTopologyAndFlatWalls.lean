module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Shared.Drawings
public import Challenges.DeltaModularIP.Shared.Walls
public import Challenges.DeltaModularIP.Shared.ApexWalls

/-!
# Plane topology and a flat wall with an apex (Appendix D.6–D.7)

The plane is ℂ with its Euclidean metric. Wall coordinates use the maximum
norm. Edge labels are distinct even for parallel edges. Subgraphs keep their original labels.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function
open scoped Classical

/-! ## D.6. Plane topology -/

namespace PlaneWall

variable {V E : Type}

/-- Lemma D.10(3). The same unordered pair of faces works along the whole edge at every
positive radius with radiality and clearance from isolated vertices. The faces may coincide. -/
def EdgeSides [Fintype E] (G : Graph V E) (v : V → ℂ) (P : E → PolygonalPath)
    (faces : E → Set (Set Sphere)) : Prop :=
  ∀ e, ∀ p ∈ locus (P e).parts \ (P e).bends, ∀ r : ℝ, 0 < r →
    Radial (drawingParts P) p r →
    (∀ u, (∀ f b, G f b ≠ u) → r < Dist.dist p (v u)) →
    ∃ S T O U, (∃ u, directions (drawingParts P) p = {u,-u}) ∧
      sectors p r (directions (drawingParts P) p) = {S,T} ∧ S ≠ T ∧
      Face v P O ∧ Face v P U ∧ liftPlane S ⊆ O ∧ liftPlane T ⊆ U ∧ faces e = {O,U}

/-- Lemma D.10(4). The outgoing unit direction of an edge end. -/
def endRay (P : PolygonalPath) (b : Bool) : ℂ :=
  let d := if b then P.w (P.n-1) - P.w P.n else P.w 1 - P.w 0
  d / ‖d‖

/-- Lemma D.10(4). Each edge end gives one radius, including both ends of a loop.
The sector assertions hold in every radial disk clear of isolated vertices.
At degree one the preceding and following sectors coincide. -/
def VertexSectors [Fintype E] (G : Graph V E) (v : V → ℂ) (P : E → PolygonalPath)
    (faces : E → Set (Set Sphere)) : Prop :=
  ∀ q, (∃ e b, G e b = q) →
    let p := v q
    let R := directions (drawingParts P) p
    Set.BijOn (fun eb : E × Bool ↦ endRay (P eb.1) eb.2) {eb | G eb.1 eb.2 = q} R ∧
    ∀ r : ℝ, 0 < r → Radial (drawingParts P) p r →
      (∀ u, (∀ f b, G f b ≠ u) → r < Dist.dist p (v u)) →
      (∀ S ∈ sectors p r R, ∃ O, Face v P O ∧ liftPlane S ⊆ O) ∧
      ∀ e b, G e b = q → ∀ a t c, Consecutive R a t → Consecutive R t c →
        ray t = endRay (P e) b →
        ∃ O U, Face v P O ∧ Face v P U ∧ faces e = {O,U} ∧
          liftPlane (sector p r a t) ⊆ O ∧
          liftPlane (sector p r t c) ⊆ U ∧
          (R.ncard = 1 → sector p r a t = sector p r t c ∧ O = U)

end PlaneWall

open PlaneWall

/-- Lemma D.10 (Local structure). In a sufficiently small disk the set consists
of distinct radii, each contained in its incident segment. The intervening sectors
are connected and, for a closed curve, lie on opposite sides. In a drawing the two
faces along an edge are constant as an unordered pair and occur next to each of its ends.

`PolygonalSet` stores endpoint pairs. In `PolygonalPath.parts`, equal consecutive bends
give a singleton segment. Parts (1) and (2) require distinct endpoints explicitly.
For the drawing in (3) and (4), `PolygonalPath.Simple` requires them on each arc or loop. -/
theorem planeLocalStructure :
    (∀ (Ξ : PolygonalSet) (p : ℂ), CommonEnds Ξ → (∀ s ∈ Ξ, s.1 ≠ s.2) →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioc 0 r₀, Radial Ξ p r ∧
        (∀ a ∈ radiusEnds Ξ p, p + r • direction p a.2 ∈ linePart a.1) ∧
        ((∃ P : PolygonalPath, P.Curve ∧ locus P.parts = locus Ξ) → p ∈ locus Ξ →
          TwoSides Ξ p r)) ∧
    (∀ {V E : Type} [Fintype V] [Fintype E] (G : PlaneWall.Graph V E) (v : V → ℂ)
      (P : E → PolygonalPath), Drawing G v P →
      ∃ faces, EdgeSides G v P faces ∧ VertexSectors G v P faces) := by
  sorry

namespace PlaneWall

/-- Section D.6. A path in general position has finitely many intersections,
all away from bends and segment ends and transverse to every segment there. -/
def GeneralPosition (P : PolygonalPath) (Ξ : PolygonalSet) : Prop :=
  (locus P.parts ∩ locus Ξ).Finite ∧
  ∀ s ∈ P.parts, ∀ t ∈ Ξ, ∀ z ∈ linePart s ∩ linePart t,
    z ∈ openSegment ℝ s.1 s.2 ∧ z ≠ t.1 ∧ z ≠ t.2 ∧
    ¬ ∃ a : ℝ, s.2 - s.1 = a • (t.2 - t.1)

/-- Lemma D.11(1). Allowed bends of an extracted arc. Segment indices
distinguish two traversals of the same segment. -/
def allowedBends (P : PolygonalPath) : Set ℂ :=
  P.bends ∪ {z | ∃ i j, i < j ∧ j < P.n ∧
    z ∈ linePart (P.step i) ∩ linePart (P.step j)}

end PlaneWall

/-- Lemma D.11 (Polygonal paths). Extract an arc using only bends or multiple
points, join two finite points off Ξ in an open connected set in general
position, and join boundary points to boundary or interior points through
the interior of a polygonal disk. Part (2) also allows singleton segments in Ξ.
The perturbation avoids the lines through each such point and the fixed end
of the segment being moved, so the arc misses every singleton. -/
theorem polygonalPaths :
    (∀ P : PolygonalPath, P.w 0 ≠ P.w P.n →
      ∃ Q : PolygonalPath, Q.Arc (P.w 0) (P.w P.n) ∧ locus Q.parts ⊆ locus P.parts ∧
        Q.bends ⊆ allowedBends P) ∧
    (∀ (O : Set Sphere) (Ξ : PolygonalSet) (x y : ℂ), IsOpen O → IsConnected O → x ≠ y →
      (x : Sphere) ∈ O → (y : Sphere) ∈ O → x ∉ locus Ξ → y ∉ locus Ξ →
      ∃ Q : PolygonalPath, Q.Arc x y ∧ liftPlane (locus Q.parts) ⊆ O ∧ GeneralPosition Q Ξ) ∧
    (∀ (D : Set Sphere) (x y : ℂ), PolygonalDisk D → (x : Sphere) ∈ frontier D →
      ((y : Sphere) ∈ frontier D ∨ (y : Sphere) ∈ interior D) → x ≠ y →
      ∃ Q : PolygonalPath, Q.Arc x y ∧ liftPlane (locus Q.parts \ {x,y}) ⊆ interior D) := by
  sorry

/-- Lemma D.12 (Crossing parity). The ends of a polygonal arc in general
position off the closed curve lie on the same side exactly for even crossing count. -/
theorem crossingParity (C ζ : PolygonalPath) (x y : ℂ) (hC : C.Curve) (hζ : ζ.Arc x y)
    (hx : x ∉ locus C.parts) (hy : y ∉ locus C.parts) (h : GeneralPosition ζ C.parts) :
    (∃ O, Side (locus C.parts) O ∧ (x : Sphere) ∈ O ∧ (y : Sphere) ∈ O) ↔
      Even (locus ζ.parts ∩ locus C.parts).ncard := by
  sorry

namespace PlaneWall

/-- Lemma D.13. Boundary arcs between successive marked points, in cyclic order.
The argument next wraps around from the last point to the first. -/
def BoundaryArcs {d : ℕ} (D : Set Sphere) (x : Fin d → ℂ) (α : Fin d → PolygonalPath)
    (next : Fin d → Fin d) : Prop :=
  Injective x ∧ (∀ j, (α j).Arc (x j) (x (next j))) ∧
  frontier D = ⋃ j, liftPlane (locus (α j).parts) ∧
  ∀ j k, j ≠ k → locus (α j).parts ∩ locus (α k).parts ⊆
    ({x j, x (next j)} ∩ {x k, x (next k)})

end PlaneWall

/-- Lemma D.13 (Fans). Polygonal spokes from a finite interior point to the
cyclically ordered boundary points meet only at their center. They cut out
polygonal disks with disjoint interiors avoiding all spokes. -/
theorem polygonalFans (D : Set Sphere) (hD : PolygonalDisk D) (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (x : Fin d → ℂ) (α : Fin d → PolygonalPath) (hx : BoundaryArcs D x α (· + 1)) :
    ∃ (c : ℂ) (Y : Fin d → PolygonalPath) (F : Fin d → Set Sphere),
      (c : Sphere) ∈ interior D ∧
      (∀ j, (Y j).Arc c (x j) ∧ liftPlane (locus (Y j).parts \ {x j}) ⊆ interior D) ∧
      (∀ j k, j ≠ k → locus (Y j).parts ∩ locus (Y k).parts = {c}) ∧
      D = (⋃ j, F j) ∧
      (∀ j, PolygonalDisk (F j) ∧ frontier (F j) =
        liftPlane (locus (Y j).parts ∪ locus (α j).parts ∪ locus (Y (j+1)).parts)) ∧
      Pairwise (fun j k ↦ Disjoint (interior (F j)) (interior (F k))) ∧
      ∀ j k, Disjoint (interior (F j)) (liftPlane (locus (Y k).parts)) := by
  sorry

/-- Lemma D.14 (Straightening a drawing). A topological drawing in a closed
disk yields a polygonal drawing in the plane, including loops and parallel edges. -/
theorem straightenDrawing {V E X : Type} [Fintype V] [Fintype E] [TopologicalSpace X]
    (G : PlaneWall.Graph V E) (h : X ≃ₜ Metric.closedBall (0 : ℂ) 1) (v : V → X) (C : E → Set X)
    (drawn : TopDrawing G v C) :
    ∃ v' P, Drawing G v' P := by
  sorry

/-! ## D.7. Splits, bricks and trees on triangles

In the notation of Section 8, `Disk.Graph.tail` and `Disk.Graph.head` correspond to the
`false` and `true` ends of a `PlaneWall.Graph`. The coordinates of `Disk.Point r` and
`Disk.WallEdge r` range over `sites r` and `links r`. Both walls assign the interior of
a subdivided edge to its first endpoint in increasing coordinate order.

For a full wall, `Disk.Wall.rim` traces the boundary by coordinates and `Wall.perimeter`
uses the edges in just one brick. Both compasses add the vertices reachable from the
wall interior off that boundary. `Disk.division` and `Disk.rural` take the compass as
the whole graph. `Rural` specifies its vertices and edges in the ambient graph.
-/

/-- Appendix D.7 (F1), Splits and components. Orthogonal complementation
preserves splits and components. Projection and section preserve restricted
splits, so their components refine the old ones. -/
theorem splitsAndComponents {E : Type} [Fintype E] (V : BinarySpace E) :
    (∀ Y, Splits V Y → Splits (dual V) Y ∧ ∀ D : Set E,
      Splits (proj V D) (Subtype.val ⁻¹' Y) ∧ Splits (sect V D) (Subtype.val ⁻¹' Y)) ∧
    (∀ e f, Together V e f ↔ Together (dual V) e f) ∧
    ∀ (D : Set E) (e f : D), Together (proj V D) e f ∨ Together (sect V D) e f →
      Together V e.val f.val := by
  sorry

/-- Appendix D.7 (F2), Elementary vectors. The support of an elementary
vector is contained in a single component. -/
theorem elementaryInComponent {E : Type} [Fintype E] (V : BinarySpace E)
    (x : E → ZMod 2) (hx : Elementary V x) :
    ∃ Y, Component V Y ∧ support x ⊆ Y := by
  sorry

/-- Appendix D.7 (F3), Projection ranks. Connectivity is the rank excess
and the dimension of the common span. Rank additivity characterizes a split
of a projection, and connectivity adds across a direct sum. -/
theorem projectionRanks {E : Type} [Fintype E] (V : BinarySpace E) (Y : Set E) :
    conn V Y + finrank (ZMod 2) V = rankOn V Y + rankOn V Yᶜ ∧
    conn V Y = finrank (ZMod 2) ↥(forms V Y ⊓ forms V Yᶜ) ∧
    (∀ Y₁ Y₂ : Set E, Disjoint Y₁ Y₂ →
      (Splits (proj V (Y₁ ∪ Y₂)) (Subtype.val ⁻¹' Y₁) ↔
        rankOn V Y₁ + rankOn V Y₂ = rankOn V (Y₁ ∪ Y₂))) ∧
    ∀ D, Splits V D → conn V Y =
      conn (sect V D) (Subtype.val ⁻¹' Y) + conn (sect V Dᶜ) (Subtype.val ⁻¹' Y) := by
  sorry

/-- Appendix D.7 (F4), Dual projection. Orthogonality exchanges projection
and section, and the dual projection rank is |Y| − dim V + r_V(Yᶜ). -/
theorem dualProjectionRank {E : Type} [Fintype E] (V : BinarySpace E) (Y : Set E) :
    dual (proj V Y) = sect (dual V) Y ∧
    rankOn (dual V) Y + finrank (ZMod 2) V = Y.ncard + rankOn V Yᶜ := by
  sorry

/-- Appendix D.7 (F5), Connectivity of minors and nearby spaces. A minor
cannot increase the order of a restricted cut. Distance t changes the order
of any cut by at most 2t. -/
theorem connectivityOfMinors {E : Type} [Fintype E] (V : BinarySpace E) (Y : Set E) :
    (∀ (E' : Set E) (V' : BinarySpace E'), MinorOn V E' V' →
      conn V' (Subtype.val ⁻¹' Y) ≤ conn V Y) ∧
    ∀ (V' : BinarySpace E) (t : ℕ), dist V V' ≤ t →
      |(conn V Y : ℤ) - conn V' Y| ≤ 2 * (t : ℤ) := by
  sorry

/-- Appendix D.7 (W1), Rows and indices of bricks. In the (h−1) by (h−1)
array of bricks, neighbors within a row share a vertical wall edge and
neighbors within an index share a horizontal wall edge. -/
theorem brickArray (h : ℕ) (hh : 2 ≤ h) (a b : Brick h) :
    (a.1 = b.1 → a.2.val + 1 = b.2.val →
      ∃ l ∈ brickLinks a ∩ brickLinks b, l.1.1 = l.2.1) ∧
    (a.1.val + 1 = b.1.val → a.2 = b.2 →
      ∃ l ∈ brickLinks a ∩ brickLinks b, l.1.2 = l.2.2) := by
  sorry

/-- Appendix D.7 (W2), Incidences of bricks. Every subedge lies in a brick,
each wall vertex in at most three. Each brick meets at most twelve others
and is within distance two of each of its wall vertices. -/
theorem brickIncidences {V E : Type} [Fintype V] [Fintype E] {G : PlaneWall.Graph V E}
    (H : Wall G) (full : H.omitted = ∅) :
    (∀ e ∈ H.edges, ∃ b, e ∈ H.brick b) ∧
    (∀ u ∈ sites H.h, {b : Brick H.h | u ∈ brickSites b}.ncard ≤ 3) ∧
    ∀ b : Brick H.h,
      {a | a ≠ b ∧ (ends G (H.brick a) ∩ ends G (H.brick b)).Nonempty}.ncard ≤ 12 ∧
      ∀ u ∈ brickSites b, ∀ v ∈ brickSites b, ‖coord u - coord v‖ ≤ 2 := by
  sorry

/-- Appendix D.7 (W3), Rectangles and frames. Subedges meeting W form a
connected graph containing all owned vertices. The bricks in W are connected
by shared wall edges and cover all paths at least three inside W. -/
theorem bricksInRectangles {V E : Type} [Fintype V] [Fintype E] {G : PlaneWall.Graph V E}
    (H : Wall G) (full : H.omitted = ∅) (W : Set Point) (shape : Rectangular H.h W) :
    let S := {e ∈ H.edges | (H.location e ∩ W).Nonempty}
    let B := {b : Brick H.h | brickSites b ⊆ W}
    let T := ⋃ b ∈ B, H.brick b
    Linked G S (ends G S) ∧ (∀ u ∈ W, H.owns u ⊆ ends G S) ∧
    B.Nonempty ∧ (∀ a b : B, Relation.ReflTransGen
      (fun i j : B ↦ (brickLinks i.val ∩ brickLinks j.val).Nonempty) a b) ∧
    ∀ l ∈ links H.h, (∀ v ∈ sites H.h \ W,
      3 ≤ ‖coord l.1 - coord v‖ ∧ 3 ≤ ‖coord l.2 - coord v‖) →
      H.path l ⊆ T ∧ ends G (H.path l) ⊆ ends G T := by
  sorry

/-- Lemma D.15 (Mixed bricks). A cut of order at most k mixes at most 13k
bricks. For h > 13k+1 one shore meets at most (13k)² bricks and 6(13k)² wall
edges, uniquely under the stated size bound. The elementary cut space and its
dual both have branch-width at least (h−1)/32. -/
theorem mixedBricks {W E : Type} [Fintype W] [Fintype E] {G : PlaneWall.Graph W E}
    (H : Wall G) (full : H.omitted = ∅) (V : BinarySpace E)
    (cycles : ∀ y : E → ZMod 2, y ≠ 0 → support y ⊆ H.edges →
      (y ∈ dual V ↔ odd G y = 0)) (Y : Set E) (k : ℕ) (order : conn V Y ≤ k) :
    (H.mixed Y).ncard ≤ 13*k ∧
    (H.h > 13*k+1 → (∃ Y' ∈ ({Y,Yᶜ} : Set (Set E)), H.Small k Y') ∧
      ((H.h-1)^2 > 2*(13*k)^2 → ∃! Y', Y' ∈ ({Y,Yᶜ} : Set (Set E)) ∧ H.Small k Y')) ∧
    H.h - 1 ≤ 32 * branchWidth (cut (elementaryWall H.h)) ∧
    H.h - 1 ≤ 32 * branchWidth (dual (cut (elementaryWall H.h))) := by
  sorry

/-- Lemma D.16 (Exposed linear forms). If the binary space V is connected, any two nonzero
forms on V are both one on some elementary vector of V. If V₀ is connected and V/V₀ has
dimension at most two, each nonzero form on V/V₀ has an elementary representative in V₀⊥.
Pinning the support of any such representative to zero leaves exactly the kernel. -/
theorem exposedLinearForms {Y : Type} [Fintype Y] (V : BinarySpace Y) :
    (PlaneWall.ConnectedSpace V → ∀ ψ₁ ψ₂ : V →ₗ[ZMod 2] ZMod 2, ψ₁ ≠ 0 → ψ₂ ≠ 0 →
      ∃ t : V, Elementary V t.val ∧ ψ₁ t = 1 ∧ ψ₂ t = 1) ∧
    ∀ V₀ ≤ V, PlaneWall.ConnectedSpace V₀ → finrank (ZMod 2) (Classes V V₀) ≤ 2 →
      ∀ f : Classes V V₀ →ₗ[ZMod 2] ZMod 2, f ≠ 0 →
        let represents := fun t ↦ Elementary (dual V₀) t ∧
          ∀ x : V, t ⬝ᵥ x.val = f (coset V V₀ x)
        (∃ t, represents t) ∧ ∀ t, represents t →
          coset V V₀ '' {x : V | ∀ e ∈ support t, x.val e = 0} = (LinearMap.ker f : Set _) := by
  sorry

/-- Lemma D.17 (Trees on triangles). For a partition into singletons and
zero-sum triples, branch-width at most k gives a cubic tree on the classes
with every cut of connectivity at most 4k. -/
theorem treesOnTriangles {J I : Type} [Fintype J] [Fintype I] (V : BinarySpace J)
    (tag : J → I) (onto : Surjective tag) (many : 2 ≤ Nat.card I)
    (classes : ∀ i, let T := tag ⁻¹' {i}
                    T.ncard = 1 ∨ (T.ncard = 3 ∧ ∀ x ∈ V, ∑ e ∈ T.toFinset, x e = 0))
    (k : ℕ) (width : branchWidth V ≤ k) :
    ClassTree V tag (4*k) Set.univ := by
  sorry

/-! ## Theorem 8.14, Steps 1–5. The central wall and admissible regions -/

/-- Theorem 8.14, Step 3 (L), Locality. Under the standing assumptions of
Steps 1–3 each subedge reads its two ends and each retained part has its
charges and potential readings confined to vertices owned by wall vertices in its location. -/
theorem apexLocality {p b α : ℕ} (A : Central p b α) :
    ∀ e : A.R, let owned := ⋃ u ∈ A.loc e, A.Hc.owns u
               (e.val ∈ A.Hc.edges → Set.range (A.G e.val) ⊆ owned ∧
                 ∀ a, gradient A.G a e.val = a (A.G e.val true) - a (A.G e.val false)) ∧
               ∀ Q ∈ A.retained, e.val ∈ Q →
                 (∀ z ∈ A.T, support z ⊆ Q → support (A.charge z) ⊆ owned) ∧
                 ∃ φ : (A.Vtx → ZMod 2) →ₗ[ZMod 2] (A.E → ZMod 2),
                   (∀ a, ∀ z ∈ A.T, support z ⊆ Q → φ a ⬝ᵥ z = a ⬝ᵥ A.charge z) ∧
                   ∀ a a', Set.EqOn a a' owned → Set.EqOn (φ a) (φ a') Q := by
  sorry

/-- Theorem 8.14, Claim 1 (The spaces V̌ and V̌ᗮ). Under the standing assumptions
of Steps 1–3, V̌ consists of central gradients with the retained charge equations.
In the dual, the retained part lies in T_R and its charge is the odd vertex set.
Potentials outside the central wall are immaterial. -/
theorem apexCentralSpaces {p b α : ℕ} (A : Central p b α) :
    (∀ x, x ∈ A.checkV ↔ ∃ a, Set.EqOn (A.extend x) (gradient A.G a) A.Hc.edges ∧
      ∀ z ∈ A.TR, A.extend x ⬝ᵥ z = a ⬝ᵥ A.charge z) ∧
    ∀ x, x ∈ dual A.checkV ↔
      let y := A.Hc.edges.indicator (A.extend x)
      let z := A.FR.indicator (A.extend x)
      z ∈ A.TR ∧ odd A.G y = A.charge z := by
  sorry

/-- Theorem 8.14, Claim 2 (Independence across an annulus). Under the standing
assumptions through Step 5, for either polarity the joint projection onto
inside and outside splits along the inside. -/
theorem independenceAcrossAnnulus {p b α : ℕ} (A : Central p b α) (U : Region)
    (annulus : U.inner.isSome) (admissible : Admissible A U) (V : BinarySpace A.R)
    (polarity : V = A.checkV ∨ V = dual A.checkV) :
    Splits (proj V (inside A U ∪ outside A U)) (Subtype.val ⁻¹' inside A U) := by
  sorry

/-- Theorem 8.14, Claim 3 (Connectivity of a region). For every admissible region,
each projection of either polarity retaining all elements meeting the region has a
component containing all elements touching its middle. For fixed p, b and α, the whole
central space is connected for all sufficiently large central wall orders. -/
theorem connectivityOfRegion (p b α : ℕ) :
    (∀ (A : Central p b α) (U : Region), Admissible A U →
      ∀ E' : Set A.R, touching A U ⊆ E' → ∀ V : BinarySpace A.R, V = A.checkV ∨ V = dual A.checkV →
        ∃ C, ProjectionComponent V E' C ∧ touching A U.middle ⊆ C) ∧
    ∀ᶠ h in Filter.atTop, ∀ A : Central p b α, A.Hc.h = h → PlaneWall.ConnectedSpace A.checkV := by
  sorry

/-- Theorem 8.14, Claim 4 (The graph Γ₀ and device compression). Under the
standing assumptions through Step 7, V̄₀ is a loopless cut space and the
specified devices, leaving the elements outside the groups unchanged,
compress V̌' to V̄₀. -/
theorem apexDeviceCompression {p b α : ℕ} {A : Central p b α} (P : Pieces A) :
    (∃ (W : Type) (_ : Fintype W) (Γ₀ : PlaneWall.Graph W P.J),
      (∀ j, Γ₀ j false ≠ Γ₀ j true) ∧ P.bar = cut Γ₀) ∧
    P.D.Realizes P.U P.bar := by
  sorry

/-- Theorem 8.14, Claim 5 (Rank transfer). Under the standing assumptions
through Step 7 the primal and dual projection ranks differ by the stated
additive corrections. Disjoint families split simultaneously in the two
representations, also in the dual, and their primal connectivities agree. -/
theorem apexRankTransfer {p b α : ℕ} {A : Central p b α} (P : Pieces A) :
    (∀ Y ⊆ P.family,
      rankOn P.U (⋃₀ Y) = rankOn P.bar (P.exposed Y) + P.correction Y ∧
      rankOn (dual P.U) (⋃₀ Y) + (P.exposed Y).ncard + P.correction Y =
        rankOn (dual P.bar) (P.exposed Y) + (⋃₀ Y).ncard) ∧
    ∀ Y₁ ⊆ P.family, ∀ Y₂ ⊆ P.family, Disjoint Y₁ Y₂ →
      let D := ⋃₀ (Y₁ ∪ Y₂)
      let J := P.exposed (Y₁ ∪ Y₂)
      let S := (Subtype.val : D → A.R) ⁻¹' (⋃₀ Y₁)
      let T := (Subtype.val : J → P.J) ⁻¹' P.exposed Y₁
      (Splits (proj P.U D) S ↔ Splits (proj P.bar J) T) ∧
      (Splits (proj (dual P.U) D) S ↔ Splits (proj (dual P.bar) J) T) ∧
      conn (proj P.U D) S = conn (proj P.bar J) T := by
  sorry

/-- Theorem 8.14, Claim 6 (Pieces near the center). Under the standing
assumptions through Step 9, for large central walls a piece reaching u in
the quarter-box lies within θ/2 of u and has diameter at most θ. -/
theorem apexPieceDiameter (p b α : ℕ) :
    ∀ᶠ h in Filter.atTop, ∀ (A : Central p b α) (_ : A.Hc.h = h) (P : Pieces A),
      ∀ Y ∈ P.family, ∀ u ∈ box h (1/4), u ∈ A.locations Y →
        A.locations Y ⊆ ballSites h (coord u) (theta α / 2) ∧
        ∀ v ∈ A.locations Y, ∀ w ∈ A.locations Y, ‖coord v - coord w‖ ≤ theta α := by
  sorry

/-- Theorem 8.14, Claim 7 (Supports of regions). Under the standing assumptions
through Step 10 for large central walls, the support cut spaces are connected.
The supports and Γ₀ without isolates are connected without cut vertices.
Different regions use disjoint families of pieces and share at most one vertex. -/
theorem apexRegionSupports (p b α p' : ℕ) :
    ∀ᶠ h in Filter.atTop, ∀ (A : Central p b α) (_ : A.Hc.h = h) (P : Pieces A)
      (S : Supports P p'),
      let regions := insert (diskB h) (bands h α p')
      (∀ U ∈ regions, let J := P.supportEdges U
                      proj P.bar J = cutOn S.Γ J ∧ PlaneWall.ConnectedSpace (proj P.bar J) ∧
                      NoCut S.Γ J) ∧
      NoCut S.Γ Set.univ ∧
      ∀ U ∈ regions, ∀ U' ∈ regions, U ≠ U' →
        Disjoint (P.regionPieces U) (P.regionPieces U') ∧
        (ends S.Γ (P.supportEdges U) ∩ ends S.Γ (P.supportEdges U')).ncard ≤ 1 := by
  sorry

/-- Theorem 8.14, Claim 8 (Branch-width of the disk support). Under the
standing assumptions through Step 11 along the current subsequence, as the
central wall orders tend to infinity so do the branch-widths of the cut
spaces of Γ_B, the projections of V̄₀ to J(B). -/
theorem apexDiskWidth {p b α p' : ℕ} (A : ℕ → Central p b α) (P : ∀ i, Pieces (A i))
    (S : ∀ i, Supports (P i) p')
    (polarity : (∀ i, (P i).U = (A i).checkV) ∨ (∀ i, (P i).U = dual (A i).checkV))
    (grow : Filter.Tendsto (fun i ↦ (A i).Hc.h) Filter.atTop Filter.atTop) :
    (∀ i, cutOn (S i).Γ ((P i).supportEdges (diskB (A i).Hc.h)) =
      proj (P i).bar ((P i).supportEdges (diskB (A i).Hc.h))) ∧
    Filter.Tendsto (fun i ↦ (P i).diskWidth) Filter.atTop Filter.atTop := by
  sorry

/-! ## Theorem 8.14, Step 12. Flat subwalls and a band -/

/-- Theorem 8.14, Claim 9 (Inner and outer pieces). Under the standing
assumptions of Step 12, off the chosen band all pieces are inner or outer,
the disk pieces are inner and fringe pieces outer. The section splits and
no vertex off the band is incident with edges of both kinds. -/
theorem apexBandSeparation (p b α p' : ℕ) :
    ∀ᶠ h in Filter.atTop, ∀ (A : Central p b α) (_ : A.Hc.h = h) (P : Pieces A)
      (S : Supports P p') (F : FlatWalls S),
      let U := F.bandA
      let Jin := P.exposed (P.inner U)
      let Jout := P.exposed (P.outer U)
      (P.family \ P.regionPieces U ⊆ P.inner U ∪ P.outer U) ∧
      P.regionPieces (diskB h) ⊆ P.inner U ∧
      (∀ Y ∈ P.family, (Y ∩ A.fringe).Nonempty → Y ∈ P.outer U) ∧
      Splits (sect P.bar (Jin ∪ Jout)) (Subtype.val ⁻¹' Jin) ∧
      ends S.Γ Jin ∩ ends S.Γ Jout ⊆ ends S.Γ (P.supportEdges U) := by
  sorry

/-- Theorem 8.14, Claim 10 (Compasses). Under the standing assumptions of
Step 12 each enlarged compass meets H' only on its subwall. The four are
disjoint and some miss the remaining band. For each such choice the smaller
compass is contained in the larger, is flat with a rural division, and has
only inner vertices and incident edges. -/
theorem apexCompasses (p b α p' : ℕ) :
    ∀ᶠ h in Filter.atTop, ∀ (A : Central p b α) (_ : A.Hc.h = h) (P : Pieces A)
      (S : Supports P p') (F : FlatWalls S),
      (∀ j, F.plus j ∩ F.H'.vertices ⊆ (F.H j).vertices) ∧
      Pairwise (fun j k ↦ Disjoint (F.plus j) (F.plus k)) ∧
      (∃ j, Disjoint (F.plus j) F.bandVertices) ∧
      ∀ j, Disjoint (F.plus j) F.bandVertices →
        let H := F.H j
        let D := H.compass F.remaining
        let K := induced S.Γ F.remaining D
        D ⊆ F.plus j ∧ K ⊆ induced S.Γ (F.remaining ∪ F.H'.edges) (F.plus j) ∧
        H.Flat F.remaining ∧ Rural S.Γ D K (H.vertex ∘ corners H.h) ∧
        D ⊆ F.Vin ∧ ∀ e, (Set.range (S.Γ e) ∩ D).Nonempty → e ∈ P.exposed (P.inner F.bandA) := by
  sorry

end GroupOptimization.DeltaModularIP
