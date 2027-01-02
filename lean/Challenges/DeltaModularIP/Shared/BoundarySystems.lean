module

public import Challenges.DeltaModularIP.Shared.Charts
public import Challenges.DeltaModularIP.Shared.Disks
public import Challenges.DeltaModularIP.Shared.Readouts

/-!
# Boundary relations, exterior readings and the two disk settings
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

open PlaneWall (Sphere)

/-- Lemma 9.8 (Cylindrical grids). A polygonal embedding in the annulus between two boundary
circles. -/
def inAnnulus (L : Drawing G) (D₁ D₂ : Set Sphere) :=
  ClosedDisk D₁ ∧ ClosedDisk D₂ ∧ Disjoint D₁ D₂ ∧ L.polygonal ∧ L.image ⊆ annulus D₁ D₂

/-- Lemma 9.8 (Cylindrical grids). The specified paths are vertex-disjoint,
starting at the listed outer vertices and ending on the inner circle. -/
def disjointPaths (o : Fin n → U) (inner : Set U) (P : Fin n → Path G) : Prop :=
  Pairwise (fun i j ↦ Disjoint (Set.range (P i).v) (Set.range (P j).v)) ∧
    ∀ i, (P i).v 0 = o i ∧ (P i).v (Fin.last _) ∈ inner

/-- Lemma 9.8 (Cylindrical grids). The specified cycles separate the circles
and are nested from outer to inner. Their edge lists distinguish parallel edges
when assigning traversal costs in Appendix D.22. -/
def nestedCycleFamily (L : Drawing G) (D₁ D₂ : Set Sphere) (C : Fin n → Cycle G) : Prop :=
  ∃ S : Fin n → Set Sphere,
    Pairwise (fun i j ↦ Disjoint (Set.range (C i).v) (Set.range (C j).v)) ∧
    (∀ i, (C i).trace L ⊆ (D₁ ∪ D₂)ᶜ ∧ S i ∈ components ((C i).trace L)ᶜ ∧
      frontier D₂ ⊆ S i ∧ ∃ T ∈ components ((C i).trace L)ᶜ, T ≠ S i ∧ frontier D₁ ⊆ T) ∧
    ∀ i j, i < j → (C j).trace L ⊆ S i

/-- Proposition 9.9 (Transport of tests). A system consists of pairs (w, a) of a physical
vector on F and potentials on a nonempty cyclic list of n + 1 vertices. After zero pins,
only some boundary potentials may still occur. -/
abbrev System (F : Type) (n : ℕ) := Set (Bits F × Bits (Fin (n+1)))

/-- Proposition 9.9 (Transport of tests). Before pinning, the solutions (w, a) satisfy
Rw = Hu(a), where u(a) lists consecutive differences including the last gap back to the first
vertex. The proposition assumes R has full row rank. -/
def equations [Fintype F] (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (n+1)) (ZMod 2)) :
    System F n := {z | R.mulVec z.1 = H.mulVec (gaps n z.2)}

/-- Proposition 9.9 (Transport of tests). Choose the gap relation S_g with gap differences
as outputs or the vertex relation S_v with coefficients of vertex potentials as outputs. -/
inductive Boundary where
  | gap
  | vertex

/-- Proposition 9.9 (Transport of tests). S_g consists of (w, u(a)) for solutions
(w, a) in Q. S_v consists of (y, v) with y · w = v · a for every such solution. The same
formulas apply when physical pins restrict the possible potentials. -/
def Boundary.relation [Fintype F] (kind : Boundary) (Q : System F n)
    (S : BinarySpace (F ⊕ Fin (n+1))) :=
  ∀ x, x ∈ S ↔
    let y := read (ZMod 2) Sum.inl x
    let v := read (ZMod 2) Sum.inr x
    match kind with
    | .gap => ∃ a, (y,a) ∈ Q ∧ v = gaps n a
    | .vertex => ∀ z ∈ Q, y ⬝ᵥ z.1 = v ⬝ᵥ z.2

/-- Proposition 9.9 (Transport of tests). The selected relation admits error b if it is
within distance b of an even pair-generating relation on the same labelled elements. -/
def error [Fintype F] (kind : Boundary) (Q : System F n) (b : ℕ) :=
  ∃ S, kind.relation Q S ∧ admitsError S b

/-- Proposition 9.9(1) (Transport of tests). At each column basis B of R, the chart
P = R_B⁻¹ H satisfies sp(dif P) ≤ k or lam(P) ≤ k. The choice may depend on B. -/
def testsAtBases [Fintype I] (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (n+1)) (ZMod 2))
    (k : ℕ) :=
  ∀ b : I ↪ F, IsUnit (R.submatrix id b).det →
    alternative ((R.submatrix id b)⁻¹ * H).row k

/-- Proposition 9.9(2) (Transport of tests). Pin the physical coordinates in Y to zero
and project the physical vector onto X. Keep the boundary potential of each surviving pair. -/
def physicalMinor (Q : System F n) (Y X : Set F) : System X n :=
  {z | ∃ w, (w,z.2) ∈ Q ∧ (∀ i ∈ Y, w i = 0) ∧ z.1 = fun i ↦ w i.val}

/-- Proposition 9.9(2) (Transport of tests). The annular drawing meets each boundary
circle exactly at its listed vertices. Both lists are nonempty and in circular order. -/
def transportDrawing {m : ℕ} (L : Drawing G) (outer : Fin (n+1) → U) (inner : Fin (m+1) → U) :=
  ∃ D₁ D₂, inAnnulus L D₁ D₂ ∧
    Circular (frontier D₁) (L.atV ∘ outer) ∧ Circular (frontier D₂) (L.atV ∘ inner) ∧
    L.image ∩ frontier D₁ = Set.range (L.atV ∘ outer) ∧
    L.image ∩ frontier D₂ = Set.range (L.atV ∘ inner)

/-- Proposition 9.9(2) (Transport of tests). Extend the old boundary potential from
the outer list to the annular graph. Adjoin its edge differences to the physical coordinates
and use its restriction to the inner list as the new boundary potential. -/
def transport {m : ℕ} (Q : System F n) (G : Graph U E) (outer : Fin (n+1) → U)
    (inner : Fin (m+1) → U) : System (F ⊕ E) m :=
  {z | ∃ a, (read (ZMod 2) Sum.inl z.1, a ∘ outer) ∈ Q ∧
    read (ZMod 2) Sum.inr z.1 = G.gradient (ZMod 2) a ∧ z.2 = a ∘ inner}

/-- Proposition 9.9(2) (Transport of tests). If the selected relation admits error b,
it still admits error b after zero pins on Y and projection onto disjoint X. The proposition
applies this condition both before and after annular transport. -/
def preservesPins [Fintype F] (kind : Boundary) (Q : System F n) (b : ℕ) :=
  error kind Q b → ∀ Y X : Set F, Disjoint Y X → error kind (physicalMinor Q Y X) b

/-- Proposition 9.9(3) (Transport of tests). The disk boundary is a cycle through
exactly the listed vertices in their order. Its distinct edges represent the successive gaps,
including two parallel edges when the list has length two. -/
def diskDrawing (L : Drawing G) (v : Fin (n+1) → U) :=
  Injective v ∧ L.polygonal ∧ ∃ (D : Set Sphere) (e : Fin (n+1) ↪ E),
    ClosedDisk D ∧ L.image ⊆ D ∧ (∀ i, G.joins (e i) (v i) (v (next n i))) ∧
    (⋃ i, L.edge (e i)) = frontier D

/-- Proposition 9.9(3) (Transport of tests). Pair w with the gradient of a potential on
the disk graph whenever w and its boundary potential belong to Q. Forget the potential itself. -/
def fillDisk (Q : System F n) (G : Graph U E) (v : Fin (n+1) → U)
    (V : BinarySpace (F ⊕ E)) :=
  ∀ x, x ∈ V ↔ ∃ a, (read (ZMod 2) Sum.inl x, a ∘ v) ∈ Q ∧
    read (ZMod 2) Sum.inr x = G.gradient (ZMod 2) a

/-- Proposition 9.9(3) (Transport of tests) and Theorem 9.10 (Graphic amalgam at a deep
disk or an apex grid). V is within distance b of a graphic amalgam across X and its complement
on the same ground set. -/
def nearAmalgam (V : BinarySpace E) (X : Set E) (b : ℕ) :=
  ∃ W, GraphicAmalgam W X ∧ dist V W ≤ b

end GroupOptimization.DeltaModularIP.Disk

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

/-- Section 6.4. After any zero pins on physical elements, the attainable outputs
are generated by those of weight at most two. -/
def PairGenerating (S : Relation E Θ) : Prop :=
  GraphicReadouts.PairGeneratingOn fun Y : Set E ↦
    (S ⊓ LinearMap.ker (read (ZMod 2) (fun e : Y ↦ Sum.inl e.val))).map
      (GraphicReadouts.outputs E Θ)

/-- Section 6.4. The readout is the graph of a linear map on the physical space U.
Its values off U are immaterial. -/
def IsReadout (S : Relation E Θ) (U : BinarySpace E) (P : Bits E →ₗ[ZMod 2] Bits Θ) : Prop :=
  ∀ x v, Sum.elim x v ∈ S ↔ x ∈ U ∧ v = P x

/-- Section 9.3. The row test for an independently supplied coordinate basis.
The outputs on the unit preimages give the rows of the matrix. -/
def HasChartRows (S : Relation E Θ) (I : Set E) (T : Matrix I Θ (ZMod 2)) : Prop :=
  ∀ i : I, ∃ y : Bits E, (fun j : I ↦ y j) = Pi.single i 1 ∧ Sum.elim y (T i) ∈ S

/-! ## Multigraphs and drawings (Section 8) -/

/-- Section 8. An arbitrary order of the two ends retains loops and parallel edges. -/
abbrev Multigraph := Disk.Graph

namespace Multigraph

variable (Γ : Multigraph V E)

/-- Section 8. The left end is the chosen tail of an edge. -/
abbrev left := Γ.tail
/-- Section 8. The right end is the chosen head of an edge. -/
abbrev right := Γ.head

/-- Section 8. The ends of e in either order. -/
abbrev Joins := Γ.joins

/-- Section 8. The vertices incident with a set of edges. -/
def ends (A : Set E) : Set V := Γ.left '' A ∪ Γ.right '' A

/-- Section 8. Keep just the indicated edges, allowing isolated vertices. -/
def onEdges (A : Set E) : Multigraph V A :=
  ⟨fun e ↦ Γ.left e, fun e ↦ Γ.right e⟩

/-- Section 8. A path lists distinct vertices in order and an edge for each step. -/
abbrev Path := Disk.Path Γ

/-- Lemma D.55 (Contracting edges of disjoint cycles). Use the positive length and cyclic rotation
to index the same lists as
`Disk.Cycle`. This includes a loop or a pair of parallel edges. -/
structure Cycle where
  length : ℕ
  positive : 0 < length
  lists : Disk.CycleLists Γ length (finRotate length)

variable {Γ}

/-- Lemma D.56 (Thickening arcs). The number of edges in the path. -/
abbrev Path.length (P : Γ.Path) := P.len
/-- Lemma D.56 (Thickening arcs). The vertex at each position of the path. -/
abbrev Path.vertex (P : Γ.Path) := P.v
/-- Lemma D.56 (Thickening arcs). The edge at each step of the path. -/
abbrev Path.edge (P : Γ.Path) := P.e

/-- Lemma D.55 (Contracting edges of disjoint cycles). The vertex at each cyclic position. -/
abbrev Cycle.vertex (C : Γ.Cycle) := C.lists.v
/-- Lemma D.55 (Contracting edges of disjoint cycles). The edge leaving each cyclic position. -/
abbrev Cycle.edge (C : Γ.Cycle) := C.lists.e

/-- Lemma D.56 (Thickening arcs). The first vertex of a path. -/
def Path.first (P : Γ.Path) := P.vertex 0

/-- Lemma D.56 (Thickening arcs). The last vertex of a path. -/
def Path.last (P : Γ.Path) := P.vertex (Fin.last P.length)

/-- Lemma D.57 (Crossing paths and path-width). A Y–Y' path meets the terminal sets only at its
respective ends. -/
def Path.Between (P : Γ.Path) (Y Y' : Set V) : Prop :=
  range P.vertex ∩ Y = {P.first} ∧ range P.vertex ∩ Y' = {P.last}

/-- Section 8 and Lemma D.57 (Crossing paths and path-width). Connectivity of the subgraph induced
by Y. -/
def ConnectedOn (Γ : Multigraph V E) (Y : Set V) : Prop :=
  Y.Nonempty ∧ ∀ u ∈ Y, ∀ v ∈ Y, ∃ P : Γ.Path,
    P.first = u ∧ P.last = v ∧ range P.vertex ⊆ Y

/-- Definition 8.15 (Deep disks and apex grids with levels) and Lemma D.55 (Contracting edges of
disjoint cycles). Contract the edges in A by identifying
their ends, retaining the other labels even when they become loops. -/
def contract (Γ : Multigraph V E) (A : Set E) :
    Multigraph (Quot fun u v ↦ ∃ e ∈ A, Γ.Joins e u v) ↥(Aᶜ) :=
  ⟨fun e ↦ Quot.mk _ (Γ.left e), fun e ↦ Quot.mk _ (Γ.right e)⟩

/-- Section 8. The vertex of Γ/A represented by v. -/
def imageVertex (Γ : Multigraph V E) (A : Set E) (v : V) :
    Quot (fun u v ↦ ∃ e ∈ A, Γ.Joins e u v) := Quot.mk _ v

/-- Section 8. Edge differences of binary vertex potentials. -/
def gradient (Γ : Multigraph V E) : Bits V →ₗ[ZMod 2] Bits E :=
  read (ZMod 2) Γ.left + read (ZMod 2) Γ.right

end Multigraph

/-- Section 8. The plane containing every drawing. -/
abbrev Plane := ℝ × ℝ

/-- Section 8. The sphere, including the point at infinity. -/
abbrev Sphere := OnePoint Plane

/-- Section 8. A straight segment in the plane, viewed on the sphere. -/
def straight (x y : Plane) : Set Sphere :=
  (fun z : Plane ↦ (z : Sphere)) '' segment ℝ x y

/-- Section 8. A simple polygonal arc, given by its ordered bends. Distinct segments
may meet only at common ends. -/
def PolygonalArc (A : Set Sphere) (x y : Plane) : Prop :=
  ∃ (m : ℕ) (v : Fin (m + 1) ↪ Plane), 1 ≤ m ∧ v 0 = x ∧ v (Fin.last m) = y ∧
    let s := fun i : Fin m ↦ straight (v i.castSucc) (v i.succ)
    A = ⋃ i, s i ∧ ∀ i j, i ≠ j → s i ∩ s j ⊆
      ({↑(v i.castSucc), ↑(v i.succ)} ∩ {↑(v j.castSucc), ↑(v j.succ)} : Set Sphere)

/-- Section 8. A polygonal simple closed curve with specified bends in circular
order. Subdividing a segment permits additional bends. -/
def Traces (v : Fin n ↪ Plane) (C : Set Sphere) : Prop :=
  let s := fun i ↦ straight (v i) (v (finRotate n i))
  3 ≤ n ∧ C = ⋃ i, s i ∧ ∀ i j, i ≠ j → s i ∩ s j ⊆
    ({↑(v i), ↑(v (finRotate n i))} ∩ {↑(v j), ↑(v (finRotate n j))} : Set Sphere)

/-- Section 8. A polygonal simple closed curve. -/
def PolygonalCurve (C : Set Sphere) : Prop := ∃ (n : ℕ) (v : Fin n ↪ Plane), Traces v C

/-- Section 8. A side of a curve is a component of its complement in the sphere. -/
def Side (C U : Set Sphere) : Prop := ∃ x ∉ C, U = connectedComponentIn Cᶜ x

/-- Section 8. A polygonal closed disk is the closure of either side of its curve. -/
def PolygonalDisk (D : Set Sphere) : Prop :=
  ∃ C U, PolygonalCurve C ∧ Side C U ∧ D = closure U

/-- Section 8. Two points in the same component of the complement of C. -/
def SameSide (C : Set Sphere) (x y : Sphere) : Prop :=
  x ∉ C ∧ y ∈ connectedComponentIn Cᶜ x

/-- Section 8. A polygonal drawing with no crossings. A loop is drawn as a
simple closed curve through its vertex. -/
structure Drawing (Γ : Multigraph V E) where
  pos : V ↪ Plane
  edge : E → Set Sphere
  shape : ∀ e, if Γ.left e = Γ.right e then
      PolygonalCurve (edge e) ∧ ↑(pos (Γ.left e)) ∈ edge e
    else PolygonalArc (edge e) (pos (Γ.left e)) (pos (Γ.right e))
  vertices : ∀ v e, ↑(pos v) ∈ edge e ↔ v = Γ.left e ∨ v = Γ.right e
  meet : ∀ e f, e ≠ f → edge e ∩ edge f ⊆ {↑(pos (Γ.left e)), ↑(pos (Γ.right e))}

namespace Drawing

variable {Γ : Multigraph V E} (δ : Drawing Γ)

/-- Section 8. The position on the sphere of a drawn vertex. -/
def point (v : V) : Sphere := δ.pos v

/-- Section 8. The drawing of a set of edges, including their ends. -/
def edges (A : Set E) : Set Sphere := ⋃ e ∈ A, δ.edge e

/-- Section 8. The entire drawing, including isolated vertices. -/
def image : Set Sphere := range δ.point ∪ δ.edges Set.univ

/-- Definition 8.15 (Deep disks and apex grids with levels). The curve of a cycle in the drawing. -/
def curve (C : Γ.Cycle) := δ.edges (range C.edge)

/-- Lemma D.56 (Thickening arcs). The arc of a path, including the initial vertex even at length
zero. -/
def arc (P : Γ.Path) := insert (δ.point P.first) (δ.edges (range P.edge))

end Drawing

/-! ## The two settings and their readings (Definition 8.15) -/

/-- Section 8. The square grid with n + 1 vertices per side. -/
def grid (n : ℕ) : Multigraph (GridVertex n) (GridEdge n) := Disk.grid n

/-- Definition 8.15 (Deep disks and apex grids with levels). A grid with an apex joined to every
vertex of the top row.
The extra vertex is the none summand of Option. -/
def apexGrid (n : ℕ) : Multigraph (Option (GridVertex n)) (Fin (n + 1) ⊕ GridEdge n) where
  tail := Sum.elim (fun _ ↦ none) (some ∘ (grid n).left)
  head := Sum.elim (fun i ↦ some (i, 0)) (some ∘ (grid n).right)

/-- Definition 8.15 (Deep disks and apex grids with levels) and Lemma D.53 (Tests at a linked
boundary). A copy of a grid with apex in a multigraph. -/
structure ApexCopy (Γ : Multigraph V E) (n : ℕ) where
  vertex : Option (GridVertex n) ↪ V
  edge : Fin (n + 1) ⊕ GridEdge n ↪ E
  follows : ∀ e, Γ.Joins (edge e) (vertex ((apexGrid n).left e)) (vertex ((apexGrid n).right e))

variable {Γ : Multigraph V E}

/-- Definition 8.15 (Deep disks and apex grids with levels). The ordinary vertices of the copy. -/
def ApexCopy.square (A : ApexCopy Γ n) := range (A.vertex ∘ some)

/-- Definition 8.15 (Deep disks and apex grids with levels). The top row of the copy. -/
def ApexCopy.top (A : ApexCopy Γ n) := range fun i ↦ A.vertex (some (i, 0))

/-- Definition 8.15 (Deep disks and apex grids with levels). All elements share one label set E.
Only labels in edges use
the ends of Γ. The extra map and the free subspace vanish on edge labels. The map
depends only on boundary potentials and kills constant shifts there. -/
structure Readings (E V : Type) where
  Γ : Multigraph V E
  edges : Set E
  boundary : Set V
  extra : Bits V →ₗ[ZMod 2] Bits E
  free : BinarySpace E
  extra_zero : ∀ a, ∀ e ∈ edges, extra a e = 0
  free_zero : ∀ z ∈ free, ∀ e ∈ edges, z e = 0
  invariant : ∀ a c, (∀ v ∈ boundary, a v = c) → extra a = 0

namespace Readings

variable (G : Readings E V)

/-- Definition 8.15 (Deep disks and apex grids with levels). The graph on the actual edge labels. -/
def graph := G.Γ.onEdges G.edges

/-- Definition 8.15 (Deep disks and apex grids with levels). Inside labels as a subset of the
actual edge set. -/
def inside (I : Set E) : Set G.edges := Subtype.val ⁻¹' I

/-- Definition 8.15 (Deep disks and apex grids with levels) and (D.5). I consists of edges. The
inside and outside share
only interface vertices. O denotes the outside vertices off the interface, including
any isolated vertices allocated to the outside. -/
structure Separation (I : Set E) (θ : Θ ↪ V) (O : Set V) : Prop where
  edges : I ⊆ G.edges
  off : ∀ i, θ i ∉ O
  boundary : G.boundary ⊆ O ∪ range θ
  inner : ∀ e ∈ I, G.Γ.left e ∉ O ∧ G.Γ.right e ∉ O
  outer : ∀ e ∈ G.edges \ I, G.Γ.left e ∈ O ∪ range θ ∧ G.Γ.right e ∈ O ∪ range θ

/-- Definition 8.15(i) (Deep disks and apex grids with levels). The rim bounds the drawing.
The nested disks start at the input cycle and lie strictly inside the rim. The interface is
the input cycle's vertex set. Its cyclic order is immaterial in (D.5). The equality for
`inside` tests only actual edges. Equation (D.5) separately requires I ⊆ G.edges to exclude
extra reading labels from I. -/
def DeepDisk (I : Set E) (θ : Θ ↪ V) (n : ℕ) : Prop :=
  G.graph.ConnectedOn Set.univ ∧
  ∃ (δ : Drawing G.graph) (D : Set Sphere) (rim : G.graph.Cycle)
      (C : Fin (n + 1) → G.graph.Cycle) (B : Fin (n + 1) → Set Sphere),
    PolygonalDisk D ∧ δ.image ⊆ D ∧ frontier D = δ.curve rim ∧
    G.boundary = range rim.vertex ∧
    (∀ i, 2 ≤ (C i).length ∧ PolygonalDisk (B i) ∧ frontier (B i) = δ.curve (C i) ∧
      B i ⊆ interior D) ∧
    (∀ i j, i < j → B i ⊆ interior (B j)) ∧
    range θ = range (C 0).vertex ∧ G.inside I = {e | δ.edge e ⊆ B 0}

/-- Definition 8.15(ii) (Deep disks and apex grids with levels). Inside contractions A keep the
interface distinct. The
grid, spokes and paths specify exactly which remaining edges need to survive
inside deletions. Here n + 1 is the side length. -/
def InsideGrid (I : Set E) (θ : Θ ↪ V) (o : V) (level : V → ℕ) (n : ℕ) : Prop :=
  ∃ A : Set G.edges, A ⊆ G.inside I ∧
    let f := G.graph.imageVertex A
    let H := G.graph.contract A
    Injective (f ∘ θ) ∧
    ∃ (K : ApexCopy H n) (P : Fin (n + 1) → H.Path),
      K.vertex none = f o ∧ Disjoint K.square (range (f ∘ θ)) ∧
      (∀ e, (K.edge e).val ∈ G.inside I) ∧
      (Pairwise fun i j ↦ Disjoint (range (P i).vertex) (range (P j).vertex)) ∧
      ∀ i, (∃ v, level v = 2 * (n + 1) ∧ f v = (P i).first) ∧
        f o ∉ range (P i).vertex ∧ (P i).last ∈ K.top ∧
        range (P i).vertex ∩ K.square = {(P i).last} ∧
        ∀ j, let e := ((P i).edge j).val
             e ∈ G.inside I ∨
               (level (G.graph.left e) ∈ Set.Icc (2 * (n + 1)) (3 * (n + 1)) ∧
                level (G.graph.right e) ∈ Set.Icc (2 * (n + 1)) (3 * (n + 1)))

/-- Definition 8.15(ii) (Deep disks and apex grids with levels). Ordinary outside vertices have
levels zero through 3n.
An auxiliary value above 3n excludes all other vertices from the level sets. -/
def ApexWithLevels (I : Set E) (θ : Θ ↪ V) (O : Set V) (n : ℕ) : Prop :=
  ∃ (o : V) (level : V → ℕ), o ∈ range θ ∧ (range θ \ {o}).Nonempty ∧
    (∀ v, level v ≤ 3 * n ↔ v ∈ (O ∪ range θ) \ {o}) ∧
    {v | level v = 3 * n} = range θ \ {o} ∧
    (∀ i, 1 ≤ i → i < 3 * n → (G.Γ.onEdges (G.edges \ I)).ConnectedOn {v | level v = i}) ∧
    (∀ e ∈ G.edges \ I, G.Γ.left e ≠ o → G.Γ.right e ≠ o →
      Nat.dist (level (G.Γ.left e)) (level (G.Γ.right e)) ≤ 1) ∧
    G.boundary = insert o {v | level v = 0} ∧ G.InsideGrid I θ o level (n - 1)

/-- Definition 8.15 (Deep disks and apex grids with levels). Read differences on A and the extra
readings elsewhere.
When A omits the inside edges, their coordinates are padded by zero. -/
def readings (A : Set E) (θ : Θ → V) :
    Bits V × G.free →ₗ[ZMod 2] Bits (E ⊕ Θ) where
  toFun x := Sum.elim (fun e ↦ if e ∈ A then x.1 (G.Γ.left e) + x.1 (G.Γ.right e)
    else G.extra x.1 e + x.2.val e) (x.1 ∘ θ)
  map_add' x y := by
    funext i
    cases i <;> simp
    split <;> abel
  map_smul' c x := by
    funext i
    cases i <;> simp
    split <;> simp [mul_add]

/-- Definition 8.15 (Deep disks and apex grids with levels). V consists of all readings, with
potentials forgotten. -/
def space : BinarySpace E :=
  (LinearMap.range (G.readings G.edges id)).map (read (ZMod 2) Sum.inl)

end Readings

/-! ## Charts and tests (Section 9) -/

/-- Section 9. An even pair-generating relation on the same labels is within b. -/
def AdmitsError [Fintype Θ] (S : Relation E Θ) (b : ℕ) : Prop :=
  Disk.admitsErrorWith (fun T ↦ PairGenerating T) S b

/-- Section 9. Least rank of a change to laminar row supports. -/
def lmd [Fintype Θ] (A : Matrix E Θ (ZMod 2)) : ℕ :=
  sInf {r | ∃ B, (A - B).rank = r ∧ BinaryCharts.LaminarRowSupports B}

/-- Section 9. The gap at a vertex runs from that vertex to the next in the list C. -/
def nextVertex (C : Fin d ≃ Θ) : Equiv.Perm Θ := C.symm.trans ((finRotate d).trans C)

/-- Section 9. The column at a vertex is the sum of the two neighboring gap columns. -/
def cycd (C : Fin d ≃ Θ) (P : Matrix E Θ (ZMod 2)) : Matrix E Θ (ZMod 2) :=
  Matrix.of fun i j ↦ P i ((nextVertex C).symm j) + P i j

/-- Lemma 9.4 (Uniform alternative over bases). The columns of ℛ indexed by I give an invertible
linear map. -/
def ColumnBasis [Fintype E] (ℛ : Matrix R E (ZMod 2)) (I : Set E) : Prop :=
  Bijective (ℛ.submatrix id (Subtype.val : I → E)).mulVecLin

/-- Lemma 9.4 (Uniform alternative over bases). The matrix ℛᵢ⁻¹Y, with its rows indexed by the
chosen column basis. -/
def chart [Fintype E] [Fintype Θ] (ℛ : Matrix R E (ZMod 2)) (Y : Matrix R Θ (ZMod 2))
    (I : Set E) (hI : ColumnBasis ℛ I) : Matrix I Θ (ZMod 2) :=
  let B := LinearEquiv.ofBijective (ℛ.submatrix id (Subtype.val : I → E)).mulVecLin hI
  LinearMap.toMatrix' (B.symm.toLinearMap.comp Y.mulVecLin)

/-- Lemma 9.5 (From samples to the whole chart). Both sample implications for c, m₀ and c'. An
increasing embedding
selects the m columns in inherited cyclic order. -/
def SampleBounds (c m₀ c' : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] {m d : ℕ}, m₀ ≤ m → m ≤ d →
    ∀ P : Matrix J (Fin d) (ZMod 2),
    let sparse := fun {l : ℕ} (A : Matrix J (Fin l) (ZMod 2)) b ↦
      spd (cycd (Equiv.refl _) A) ≤ b
    ((∀ f : Fin m ↪o Fin d, sparse (P.submatrix id f) c) → sparse P c') ∧
    ((∀ f : Fin m ↪o Fin d, sparse (P.submatrix id f) c ∨ lmd (P.submatrix id f) ≤ c) →
      sparse P c' ∨ lmd P ≤ c')

/-- Theorem 9.7(1) (Boundary tests). The defining guarantee for b₁ on even graphs of linear maps.
Bounding every chart is the inequality spd* ≤ c. -/
def ThreeBasesBound (b₁ : ℕ → ℕ) : Prop :=
  ∀ (c : ℕ) {E Θ : Type} [Fintype E] [Fintype Θ] (S : Relation E Θ)
    (U : BinarySpace E) (P : Bits E →ₗ[ZMod 2] Bits Θ),
    IsReadout S U P → EvenOutputs S →
    (∀ I, CoordinateBasis U I → ∀ T, HasChartRows S I T → spd T ≤ c) →
    ∃ T U' P', IsReadout T U' P' ∧ PairMap U' P' ∧ dist S T ≤ b₁ c

/-- Theorem 9.7(2) (Boundary tests). Traverse the top, right, bottom and left sides clockwise.
Each of the four blocks has n + 1 edges, so the grid has n + 2 vertices per side. -/
def perimeter (n : ℕ) (i : Fin (4 * (n + 1))) : GridEdge (n + 1) :=
  let (s, t) := (finProdFinEquiv (m := 4) (n := n + 1)).symm i
  ![Sum.inl (t, 0), Sum.inr (Fin.last _, t),
    Sum.inl (t.rev, Fin.last _), Sum.inr (0, t.rev)] s

/-- Theorem 9.7 (Boundary tests). Combine two lists of linear readings with a common input. -/
def together {X : Type} [AddCommGroup X] [Module (ZMod 2) X]
    (u : X →ₗ[ZMod 2] Bits E) (v : X →ₗ[ZMod 2] Bits F) : X →ₗ[ZMod 2] Bits (E ⊕ F) where
  toFun x := Sum.elim (u x) (v x)
  map_add' x y := by funext i; cases i <;> simp
  map_smul' c x := by funext i; cases i <;> simp

/-- Theorem 9.7 (Boundary tests). Gradients together with matrix readings of selected differences.
-/
def gridReadings [Fintype Θ] (Γ : Multigraph V E) (select : Θ → E)
    (P : Matrix J Θ (ZMod 2)) : BinarySpace (E ⊕ J) :=
  LinearMap.range (together Γ.gradient
    (P.mulVecLin.comp ((read (ZMod 2) select).comp Γ.gradient)))

/-- Theorem 9.7(2) (Boundary tests). The guarantee for c₂(k) on clockwise perimeter readings. -/
def PerimeterBound (k c₂ : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] (n : ℕ) (P : Matrix J (Fin (4 * (n + 1))) (ZMod 2)),
    layers (gridReadings (grid (n + 1)) (perimeter n) P) ≤ k →
    spd (cycd (Equiv.refl _) P) ≤ c₂ ∨ lmd P ≤ c₂

/-- Theorem 9.7(3) (Boundary tests). The guarantee for c₃(k) on apex differences, with at least
two vertices per side. The apex edges are the left summand. -/
def ApexBound (k c₃ : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] (n : ℕ) (M : Matrix J (Fin (n + 2)) (ZMod 2)),
    layers (gridReadings (apexGrid (n + 1)) Sum.inl M) ≤ k → spd M ≤ c₃

/-- Proposition 9.9 (Transport of tests). The gap-vertex incidence matrix, with one gap after each
vertex. -/
def incGap [Fintype Θ] (C : Fin d ≃ Θ) : Matrix Θ Θ (ZMod 2) :=
  LinearMap.toMatrix' (read (ZMod 2) id + read (ZMod 2) (nextVertex C))

/-! ## Systems (Appendix D.24) -/

/-- Appendix D.24. A system relates physical vectors to interface potentials. -/
abbrev System (E Θ : Type) := Relation E Θ

variable {𝓘 : Type}

/-- Theorem 9.10 (Appendix D.24, “Responses”). The specialized exterior Σ
consists of the pairs (w, ι(a)) for (w, a) in the specialized system. -/
def specializedExterior (Ssp : System E Θ) (ι : Bits Θ →ₗ[ZMod 2] Bits 𝓘) :
    BinarySpace (E ⊕ 𝓘) :=
  Ssp.map (together (read (ZMod 2) Sum.inl) (ι.comp (read (ZMod 2) Sum.inr)))

/-- Theorem 9.10 (Appendix D.24, “Responses”). The response ρ_𝔅(τ) reads Q on the
unique vector of Σ with values τ on the inputs in B and zero on the physical elements of B. -/
def basisResponse (Q : Set E) {X : BinarySpace (E ⊕ 𝓘)} {B : Set (E ⊕ 𝓘)}
    (hB : CoordinateBasis X B) (τ : Bits 𝓘) : Bits Q :=
  let x := (Equiv.ofBijective _ hB).symm (fun b ↦ Sum.elim (0 : Bits E) τ b.val)
  fun q ↦ x.val (.inl q.val)

/-- Appendix D.24. The vertex relation Sᵥ is the orthogonal complement of the system. -/
def Sᵥ [Fintype E] [Fintype Θ] (S : System E Θ) : Relation E Θ := dual S

/-- Appendix D.24. The gap relation Sg retains w and reads successive differences u(a). -/
def Sg [Fintype Θ] (S : System E Θ) (C : Fin d ≃ Θ) : Relation E Θ :=
  S.map (together (read (ZMod 2) Sum.inl)
    ((incGap C).mulVecLin.comp (read (ZMod 2) Sum.inr)))

/-- Appendix D.24. Every potential is attainable. -/
def Free (S : System E Θ) : Prop := ∀ a, ∃ w, Sum.elim w a ∈ S

/-- Appendix D.24. Adding one to all potentials preserves the readings. -/
def TranslationInvariant (S : System E Θ) : Prop :=
  Sum.elim (0 : Bits E) (1 : Bits Θ) ∈ S

/-- Appendix D.24. Drop physical elements outside I. -/
def projectTo (S : System E Θ) (I : Set E) : System I Θ :=
  S.map (read (ZMod 2) (Sum.map Subtype.val id))

/-- Appendix D.24. Pin physical elements outside I to zero before dropping them. -/
def pinTo (S : System E Θ) (I : Set E) : System I Θ :=
  projectTo (S ⊓ LinearMap.ker (read (ZMod 2) (fun e : ↥(Iᶜ) ↦ Sum.inl e.val))) I

/-- Equation (D.5). The exterior system retains the outside readings and the
interface potentials. If I ⊆ G.edges, its physical vectors vanish on I. This inclusion
is a separate hypothesis of (D.5), since a label outside G.edges carries an extra reading. -/
def Readings.exterior (G : Readings E V) (I : Set E) (θ : Θ ↪ V) : System E Θ :=
  LinearMap.range (G.readings (G.edges \ I) θ)

/-- Equation (D.5). Inside differences, extended by zero on the outside. -/
def insideDifferences (Γ : Multigraph V E) (I : Set E) (a : Bits V) : Bits E :=
  fun e ↦ if e ∈ I then Γ.gradient a e else 0

/-- Lemma D.51 (Exterior systems). The equations ℛw = 𝒩a give exactly the pairs of the system. -/
def Presents [Fintype E] [Fintype Θ] (S : System E Θ) (ℛ : Matrix R E (ZMod 2))
    (𝒩 : Matrix R Θ (ZMod 2)) : Prop :=
  ∀ w a, Sum.elim w a ∈ S ↔ ℛ *ᵥ w = 𝒩 *ᵥ a

/-- Lemma D.52 (Vertex relations under gluing). The incidence map gives the parities of degrees,
counting loops twice. -/
def inc [Fintype V] [Fintype E] (Γ : Multigraph V E) (x : Bits E) : Bits V :=
  x ᵥ* LinearMap.toMatrix' Γ.gradient

/-- Lemma D.52 (Vertex relations under gluing). Sum coefficients in each fiber. For an inclusion
this is extension
by zero, and for identification it sums the two specified outputs. -/
def push [Fintype Θ] [Fintype V] (θ : Θ → V) (v : Bits Θ) : Bits V :=
  v ᵥ* LinearMap.toMatrix' (read (ZMod 2) θ)

/-- Lemma D.52 (Vertex relations under gluing). Compatible pairs (w,a') have (w,a' restricted to
Θ₀) in S. -/
def compatible (S : System E Θ) (θ : Θ ↪ V) :
    Submodule (ZMod 2) (Bits E × Bits V) :=
  S.comap (together (LinearMap.fst ..) ((read (ZMod 2) θ).comp (LinearMap.snd ..)))

/-- Lemma D.52(1) (Vertex relations under gluing). Adjoin the edge differences and retain the new
interface.
The sum E ⊕ F makes the physical labels and the new edges disjoint. -/
def adjoin (S : System E Θ) (Γ : Multigraph V F) (θ : Θ ↪ V) (θ₁ : Θ₁ ↪ V) :
    System (E ⊕ F) Θ₁ :=
  (compatible S θ).map (together
    (together (LinearMap.fst ..) (Γ.gradient.comp (LinearMap.snd ..)))
    ((read (ZMod 2) θ₁).comp (LinearMap.snd ..)))

/-- Lemma D.52(2) (Vertex relations under gluing). The quotient map identifies precisely u₁ and u₂.
-/
def Identifies (p : Θ → Θ₁) (u₁ u₂ : Θ) : Prop :=
  Surjective p ∧ ∀ i j, p i = p j ↔ i = j ∨ (i = u₁ ∧ j = u₂) ∨ (i = u₂ ∧ j = u₁)

/-- Lemma D.52(2) (Vertex relations under gluing). Pull back the new potential along the
identification. -/
def identify (S : System E Θ) (p : Θ → Θ₁) : System E Θ₁ :=
  S.comap (read (ZMod 2) (Sum.map id p))

/-- Lemmas D.52(4) and D.53. The glued space VΓ forgets all vertex potentials. -/
def glued (S : System E Θ) (Γ : Multigraph V F) (θ : Θ ↪ V) : BinarySpace (E ⊕ F) :=
  (compatible S θ).map (together (LinearMap.fst ..) (Γ.gradient.comp (LinearMap.snd ..)))

/-! ## The linked boundary and its constants -/

/-- Proposition 9.9(1) (Transport of tests). The defining guarantee for b₂. The alternative between
sparse differences and laminar supports may vary with the basis. -/
def TransportBound (b₂ : ℕ → ℕ) : Prop :=
  ∀ (c : ℕ) {E Θ R : Type} [Fintype E] [Fintype Θ] [Fintype R] {d : ℕ},
    0 < d → ∀ (C : Fin d ≃ Θ) (S : System E Θ) (ℛ : Matrix R E (ZMod 2))
      (ℋ : Matrix R Θ (ZMod 2)), LinearIndependent (ZMod 2) ℛ.row →
      Presents S ℛ (ℋ * incGap C) →
      (∀ I, ∀ hI : ColumnBasis ℛ I,
        let P := chart ℛ ℋ I hI
        spd (cycd C P) ≤ c ∨ lmd P ≤ c) →
      AdmitsError (Sᵥ S) (b₂ c) ∨ AdmitsError (Sg S C) (b₂ c)

/-- Equation (D.7). Choices of the bounds in Theorem 9.7 (Boundary tests) and Proposition 9.9,
and the sample parameters of Lemma 9.5 at c = c₂(k). -/
structure TestBounds (k : ℕ) where
  b₁ : ℕ → ℕ
  b₂ : ℕ → ℕ
  c₂ : ℕ
  c₃ : ℕ
  m₀ : ℕ
  c' : ℕ
  threeBases : ThreeBasesBound b₁
  transport : TransportBound b₂
  perimeterTest : PerimeterBound k c₂
  apexTest : ApexBound k c₃
  samples : SampleBounds c₂ m₀ c'

variable {k : ℕ}

/-- Equation (D.7). Four times p is a sample size at least m₀. -/
def TestBounds.p (B : TestBounds k) : ℕ := max 3 ((B.m₀ + 3) / 4)

/-- Equation (D.7). The common error budget for the two linked boundary tests. -/
def TestBounds.bL (B : TestBounds k) : ℕ :=
  max (max (B.b₁ (B.c₃ + 1)) (B.b₂ B.c')) (4 * B.p)

/-- Lemma D.53(1) (Tests at a linked boundary). The graph consists of the grid, the apex spokes and
disjoint
paths from X = Θ₀ ∖ {o} to distinct top vertices. The index n gives side n + 1. -/
def LinkedApex (Γ : Multigraph V F) (θ : Θ ↪ V) (o : Θ) : Prop :=
  ∃ (n : ℕ) (A : ApexCopy Γ n) (P : {x // x ≠ o} → Γ.Path),
    1 ≤ n ∧ A.vertex none = θ o ∧ Disjoint A.square (range θ) ∧
    (Pairwise fun i j ↦ Disjoint (range (P i).vertex) (range (P j).vertex)) ∧
    (∀ i, (P i).first = θ i ∧ θ o ∉ range (P i).vertex ∧ (P i).last ∈ A.top ∧
      range (P i).vertex ∩ A.square = {(P i).last}) ∧
    (range A.vertex ∪ ⋃ i, range (P i).vertex) = Set.univ ∧
    (range A.edge ∪ ⋃ i, range (P i).edge) = Set.univ

/-- Lemma D.53(2) (Tests at a linked boundary). The vertices in C occur in circular order on the
outer boundary.
Bends may be inserted at those vertices, with either orientation of the curve. -/
def InCircularOrder (δ : Drawing Γ) (θ : Θ ↪ V) (C : Fin d ≃ Θ) (circle : Set Sphere) :
    Prop :=
  ∃ (m : ℕ) (v : Fin m ↪ Plane) (f : Fin d ↪o Fin m),
    Traces v circle ∧ ∀ i, δ.pos (θ (C i)) = v (f i)

/-- Lemma D.53(2) (Tests at a linked boundary). Disjoint cycles nested from the outer boundary
towards the
inner boundary. The two boundary circles lie on different sides of each cycle. -/
def NestedCycles (δ : Drawing Γ) (Dout Din : Set Sphere) (r : ℕ) : Prop :=
  ∃ C : Fin r → Γ.Cycle,
    (Pairwise fun i j ↦ Disjoint (range (C i).vertex) (range (C j).vertex)) ∧
    ∀ i, Disjoint (δ.curve (C i)) (Dout ∪ Din) ∧
      ∃ U W, Side (δ.curve (C i)) U ∧ Side (δ.curve (C i)) W ∧ U ≠ W ∧
        frontier Dout ⊆ U ∧ frontier Din ⊆ W ∧ ∀ j, i < j → δ.curve (C j) ⊆ W

/-- Lemma D.53(2) (Tests at a linked boundary). A closed annulus carrying a path from each listed
vertex to
the inner circle and at least (d + 2)(p + 1) nested cycles in its open part. -/
def LinkedAnnulus (Γ : Multigraph V F) (θ : Θ ↪ V) (C : Fin d ≃ Θ) (p : ℕ) : Prop :=
  ∃ (δ : Drawing Γ) (Dout Din : Set Sphere) (P : Θ → Γ.Path),
    PolygonalDisk Dout ∧ PolygonalDisk Din ∧ Disjoint Dout Din ∧
    Disjoint δ.image (interior Dout ∪ interior Din) ∧
    InCircularOrder δ θ C (frontier Dout) ∧
    (Pairwise fun i j ↦ Disjoint (range (P i).vertex) (range (P j).vertex)) ∧
    (∀ i, (P i).first = θ i ∧ δ.point (P i).last ∈ frontier Din) ∧
    NestedCycles δ Dout Din ((d + 2) * (p + 1))

/-- Lemma D.55(1) (Contracting edges of disjoint cycles). Agreement off the neighborhood on each
vertex and surviving
edge. An edge with neither end in V(F) keeps its entire drawing. -/
def AgreesOff (δ : Drawing Γ) (F : Set E) (δ' : Drawing (Γ.contract F))
    (Nb : Set Sphere) : Prop :=
  (∀ v, {δ'.point (Γ.imageVertex F v)} \ Nb = {δ.point v} \ Nb) ∧
  (∀ e : ↥(Fᶜ), δ'.edge e \ Nb = δ.edge e \ Nb) ∧
  ∀ e : ↥(Fᶜ), Γ.left e ∉ Γ.ends F → Γ.right e ∉ Γ.ends F → δ'.edge e = δ.edge e

/-- Lemma D.55(2) (Contracting edges of disjoint cycles). C/F uses exactly the surviving edges of
C, and the
equivalence of sides is tested at all pairs of points outside Nb ∪ C. -/
def PreservesCycle (δ : Drawing Γ) (F : Set E) (δ' : Drawing (Γ.contract F))
    (Nb : Set Sphere) (C : Γ.Cycle) : Prop :=
  ∃ C' : (Γ.contract F).Cycle,
    range C'.edge = {e | e.val ∈ range C.edge} ∧ PolygonalCurve (δ'.curve C') ∧
    ∀ x ∉ Nb ∪ δ.curve C, ∀ y ∉ Nb ∪ δ.curve C,
      SameSide (δ'.curve C') x y ↔ SameSide (δ.curve C) x y

/-- Lemma D.56 (Thickening arcs). Draw the subgraph with vertices W and edges A, allowing isolates.
-/
def Drawing.subgraph (δ : Drawing Γ) (W : Set V) (A : Set E) : Set Sphere :=
  δ.point '' W ∪ δ.edges A

/-- Lemma D.57 (Crossing paths and path-width). The cut space is the space of all binary gradients.
-/
def cut (Γ : Multigraph V E) : BinarySpace E := LinearMap.range Γ.gradient

end GroupOptimization.DeltaModularIP.DiskAmalgam
