module

public import Challenges.DeltaModularIP.Shared.Drawings
public import Challenges.DeltaModularIP.Shared.Frames
public import Challenges.DeltaModularIP.Shared.Reduction

/-!
# Wall locations, rural compasses, deep disks and apex grids
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.PlaneWall

open Module Function
open scoped Classical

variable {V E X : Type}

/-- Lemma D.14 (Straightening a drawing). An arc in a topological space, with its two ends. -/
def TopArc [TopologicalSpace X] (S : Set X) (x y : X) : Prop :=
  ∃ h : Set.Icc (0 : ℝ) 1 ≃ₜ S, (h 0).val = x ∧ (h 1).val = y

/-- Lemma D.14 (Straightening a drawing). A topological drawing, with simple closed curves for
loops. -/
def TopDrawing [TopologicalSpace X] (G : Graph V E) (v : V → X) (C : E → Set X) : Prop :=
  Incidences G v C ∧ ∀ e, if G e false = G e true then
    Nonempty (Metric.sphere (0 : ℂ) 1 ≃ₜ C e) else TopArc (C e) (v (G e false)) (v (G e true))

/-! ## Splits and components -/

/-- Appendix D.7, (F1). On a finite ground set, zero connectivity means the section
on Y equals the projection onto Y. Equivalently, U is closed under restriction to Y
followed by extension by zero (`GraphicFrames.SplitsAlong`). -/
def Splits (U : BinarySpace E) (Y : Set E) := conn U Y = 0

/-- Appendix D.7, (F1). Two elements are in the same component exactly when
no split separates them. -/
def Together (U : BinarySpace E) (e f : E) : Prop :=
  ∀ Y, Splits U Y → (e ∈ Y ↔ f ∈ Y)

/-- Appendix D.7, (F2). A component is a minimal nonempty set along which
restriction followed by extension by zero preserves the space. -/
abbrev Component (U : BinarySpace E) (Y : Set E) : Prop := GraphicFrames.Component U Y

/-- Appendix D.7. A connected space has one component on a nonempty ground set. -/
def ConnectedSpace (U : BinarySpace E) := Component U Set.univ

/-- Property (F3). The rank r of a set of coordinates. -/
abbrev rankOn (U : BinarySpace E) (S : Set E) := Reduction.r U S

/-- Property (F3). The span of the indicated coordinate functionals in the dual. -/
def forms (U : BinarySpace E) (Y : Set E) :=
  Submodule.span (ZMod 2) ((fun e ↦ (LinearMap.proj e).comp U.subtype) '' Y)

/-- Property (F5). A minor retaining the original names in E'. First take
a section on D, then project onto E'. -/
abbrev MinorOn (U : BinarySpace E) (E' : Set E) (U' : BinarySpace E') : Prop :=
  Reduction.MinorOn U E' U'

export Compression (deviceSet)

/-! ## Graphs and walls -/

/-- Appendix D.7. The binary gradient, with subtraction equal to addition. -/
def gradient (G : Graph V E) : (V → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
  read (ZMod 2) (fun e ↦ G e true) - read (ZMod 2) (fun e ↦ G e false)

/-- Appendix D.7. The cut space of the graph on its given edge labels. -/
def cut (G : Graph V E) := LinearMap.range (gradient G)

/-- Appendix D.7. The indicator of the vertices of odd degree in the selected
edge set. Each end is counted, so a loop contributes twice. -/
def odd [Fintype E] (G : Graph V E) (y : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e, ∑ b : Bool, if G e b = v then y e else 0

/-- Appendix D.7. The vertices of the support of an edge set. -/
def ends (G : Graph V E) (S : Set E) : Set V := ⋃ e ∈ S, Set.range (G e)

/-- Appendix D.7. Connectivity using the given edges and vertices. Reachability
by a walk is equivalent to the existence of a path. -/
def Joined (G : Graph V E) (S : Set E) (D : Set V) (x y : V) : Prop :=
  x ∈ D ∧ y ∈ D ∧ Relation.ReflTransGen
    (fun u v ↦ u ∈ D ∧ v ∈ D ∧ ∃ e ∈ S, ∃ b, G e b = u ∧ G e (!b) = v) x y

/-- Appendix D.7. A nonempty connected subgraph. -/
def Linked (G : Graph V E) (S : Set E) (D : Set V) : Prop :=
  D.Nonempty ∧ ∀ u ∈ D, ∀ v ∈ D, Joined G S D u v

/-- Section 7.6. The elementary wall uses one-based coordinates. -/
abbrev Point := ℕ × ℕ

/-- Section 7.6. Remove the two vertices of degree one in the alternating grid. -/
def sites (h : ℕ) : Set Point :=
  {u | 1 ≤ u.1 ∧ u.1 ≤ 2*h ∧ 1 ≤ u.2 ∧ u.2 ≤ h ∧ u ≠ (1,1) ∧
    u ≠ (if h % 2 = 0 then 1 else 2*h, h)}

/-- Section 7.6. The wall edges are oriented towards increasing coordinates.
The sum at the lower end of a vertical edge must be odd. -/
def links (h : ℕ) : Set (Point × Point) :=
  {l | l.1 ∈ sites h ∧ l.2 ∈ sites h ∧
    (l.2 = (l.1.1+1,l.1.2) ∨ (l.2 = (l.1.1,l.1.2+1) ∧ Odd (l.1.1+l.1.2)))}

/-- Lemma D.15 (Mixed bricks). The elementary edges form a finite subset of two copies
of the coordinate box. -/
instance linksFinite (h : ℕ) : Fintype ↥(links h) :=
  let B := Set.finite_Icc (1,1) (2*h,h)
  have bounded : sites h ⊆ Set.Icc (1,1) (2*h,h) :=
    fun _ hu ↦ ⟨⟨hu.1,hu.2.2.1⟩,hu.2.1,hu.2.2.2.1⟩
  ((B.prod B).subset (show links h ⊆ _ from
    fun _ hl ↦ ⟨bounded hl.1,bounded hl.2.1⟩)).fintype

/-- Section 7.6. Only the surviving sites of the finite grid are wall vertices. -/
instance sitesFinite (h : ℕ) : Fintype ↥(sites h) :=
  ((Set.finite_Icc (1,1) (2*h,h)).subset (show sites h ⊆ _ from
    fun _ hu ↦ ⟨⟨hu.1,hu.2.2.1⟩,hu.2.1,hu.2.2.2.1⟩)).fintype

/-- Lemma D.15 (Mixed bricks). Both ends of every elementary edge are surviving sites. -/
def elementaryWall (h : ℕ) : Graph ↥(sites h) ↥(links h) :=
  fun l b ↦ if b then ⟨l.val.2, l.property.2.1⟩ else ⟨l.val.1, l.property.1⟩

/-- Sections 7 and 8.1. A subdivision in G. The internal vertices of the
paths are new and distinct. Only the indicated index ranges are used. Whole
paths may be omitted in the input of Theorem 8.14 only. -/
structure Wall (G : Graph V E) where
  h : ℕ
  order : 2 ≤ h
  omitted : Set (Point × Point)
  valid : omitted ⊆ links h
  vertex : Point → V
  distinct : Set.InjOn vertex (sites h)
  length : Point × Point → ℕ
  atStep : Point × Point → ℕ → V
  edge : Point × Point → ℕ → E
  positive : ∀ l ∈ links h \ omitted, 0 < length l
  start : ∀ l ∈ links h \ omitted, atStep l 0 = vertex l.1
  finish : ∀ l ∈ links h \ omitted, atStep l (length l) = vertex l.2
  fresh : ∀ l ∈ links h \ omitted, ∀ i, 0 < i → i < length l →
    atStep l i ∉ vertex '' sites h
  privateVertices : Set.InjOn (fun p ↦ atStep p.1 p.2)
    {p : (Point × Point) × ℕ | p.1 ∈ links h \ omitted ∧ 0 < p.2 ∧ p.2 < length p.1}
  privateEdges : Set.InjOn (fun p ↦ edge p.1 p.2)
    {p : (Point × Point) × ℕ | p.1 ∈ links h \ omitted ∧ p.2 < length p.1}
  incident : ∀ l ∈ links h \ omitted, ∀ i < length l,
    ∃ b, G (edge l i) b = atStep l i ∧ G (edge l i) (!b) = atStep l (i+1)

variable {G : Graph V E}

/-- Appendix D.7. Subedges of the path of a wall edge l. -/
def Wall.path (H : Wall G) (l : Point × Point) : Set E :=
  {e | l ∈ links H.h \ H.omitted ∧ ∃ i < H.length l, H.edge l i = e}

/-- Appendix D.7. All subedges of H. -/
def Wall.edges (H : Wall G) : Set E := ⋃ l ∈ links H.h, H.path l

/-- Section 8.1. Original vertices and subdivision vertices of H. -/
def Wall.vertices (H : Wall G) := H.vertex '' sites H.h ∪ ends G H.edges

/-- Section 8.1. A wall vertex owns itself and the internal vertices of
the paths leaving it towards increasing coordinates. -/
def Wall.owns (H : Wall G) (u : Point) : Set V :=
  {v | u ∈ sites H.h ∧ (v = H.vertex u ∨ ∃ l ∈ links H.h \ H.omitted, l.1 = u ∧
    ∃ i, 0 < i ∧ i < H.length l ∧ H.atStep l i = v)}

/-- Appendix D.7. The location of a subedge is the pair of original endpoints. -/
def Wall.location (H : Wall G) (e : E) : Set Point :=
  {u | ∃ l ∈ links H.h, e ∈ H.path l ∧ u ∈ ({l.1,l.2} : Set Point)}

/-- Property (W1). A brick is indexed by its row and its position from
the left, both shifted down by one for Fin. -/
abbrev Brick (h : ℕ) := Fin (h-1) × Fin (h-1)

/-- Property (W1). The six vertices between consecutive vertical wall edges. -/
def brickSites {h : ℕ} (b : Brick h) : Set Point :=
  let x := 2*b.2.val + 2 - b.1.val % 2
  let y := b.1.val + 1
  Set.Icc x (x+2) ×ˢ Set.Icc y (y+1)

/-- Property (W1). The wall edges of the six-cycle are the links between
its six vertices. -/
def brickLinks {h : ℕ} (b : Brick h) : Set (Point × Point) :=
  {l ∈ links h | l.1 ∈ brickSites b ∧ l.2 ∈ brickSites b}

/-- Property (W2). The subedges of a brick of H. -/
def Wall.brick (H : Wall G) (b : Brick H.h) := ⋃ l ∈ brickLinks b, H.path l

/-- Property (W2). Embed the integer coordinates in the maximum-norm plane. -/
def coord (u : Point) : ℝ × ℝ := (u.1, u.2)

/-- Property (W3). An integer coordinate rectangle in the wall's box,
with at least four columns and at least four rows. -/
structure Rectangle (h : ℕ) where
  lo : Point
  hi : Point
  lower : 1 ≤ lo.1 ∧ 1 ≤ lo.2
  upper : hi.1 ≤ 2*h ∧ hi.2 ≤ h
  size : lo.1+3 ≤ hi.1 ∧ lo.2+3 ≤ hi.2

/-- Property (W3). A rectangle or a frame with a gap of at least four
in each direction. -/
def Rectangular (h : ℕ) (W : Set Point) : Prop :=
  ∃ R : Rectangle h,
    W = sites h ∩ Set.Icc R.lo R.hi ∨
    ∃ S : Rectangle h, R.lo + (4,4) ≤ S.lo ∧ S.hi + (4,4) ≤ R.hi ∧
      W = (sites h ∩ Set.Icc R.lo R.hi) \ Set.Icc S.lo S.hi

/-- Lemma D.15 (Mixed bricks). A mixed brick has subedges of both colors. -/
def Wall.mixed (H : Wall G) (Y : Set E) : Set (Brick H.h) :=
  {b | (H.brick b ∩ Y).Nonempty ∧ (H.brick b \ Y).Nonempty}

/-- Lemma D.15(2) (Mixed bricks). The two bounds on the small side. -/
def Wall.Small (H : Wall G) (k : ℕ) (Y : Set E) : Prop :=
  {b | (H.brick b ∩ Y).Nonempty}.ncard ≤ (13*k)^2 ∧
  {l ∈ links H.h | (H.path l ∩ Y).Nonempty}.ncard ≤ 6*(13*k)^2

/-- Lemma D.16 (Exposed linear forms). The quotient of a space by a subspace of the same ambient
coordinate space. The denominator is restricted to the numerator. -/
abbrev Classes (U W : BinarySpace E) := U ⧸ (W.comap U.subtype)

/-- Lemma D.16 (Exposed linear forms). The class of a vector of U modulo W. -/
def coset (U W : BinarySpace E) : U →ₗ[ZMod 2] Classes U W := (W.comap U.subtype).mkQ

/-- Lemma D.17 (Trees on triangles). A tree on the classes rooted at a subdivided edge. Each fork
has two nonempty branches. Suppressing the root gives inner degrees three. -/
inductive ClassTree (U : BinarySpace E) (tag : E → X) (w : ℕ) : Set X → Prop where
  | leaf (x : X) (bound : conn U (tag ⁻¹' {x}) ≤ w) : ClassTree U tag w {x}
  | fork {S T : Set X} (left : ClassTree U tag w S) (right : ClassTree U tag w T)
      (separate : Disjoint S T) (bound : conn U (tag ⁻¹' (S ∪ T)) ≤ w) :
      ClassTree U tag w (S ∪ T)

/-! ## Theorem 8.14, Steps 1–3. From the input square to the central subwall -/

/-- Section 8.1. A square of side n has n consecutive rows and columns. -/
def Square (h n : ℕ) (S : Set Point) : Prop :=
  ∃ u : Point, 1 ≤ u.1 ∧ 1 ≤ u.2 ∧ u.1+n ≤ 2*h+1 ∧ u.2+n ≤ h+1 ∧
    S = {v ∈ sites h | u.1 ≤ v.1 ∧ v.1 < u.1+n ∧ u.2 ≤ v.2 ∧ v.2 < u.2+n}

/-- Section 8.4. A subwall is an even translate of the smaller elementary
wall with the same subdivided paths in the ambient graph. -/
def Subwall (K H : Wall G) (d : Point) : Prop :=
  K.omitted = ∅ ∧ Even d.1 ∧ Even d.2 ∧ d.1 + 2*K.h ≤ 2*H.h ∧ d.2 + K.h ≤ H.h ∧
  (∀ u ∈ sites K.h, K.vertex u = H.vertex (d + u)) ∧
  ∀ l ∈ links K.h, let m := (d + l.1, d + l.2)
                   m ∉ H.omitted ∧ K.length l = H.length m ∧
                   (∀ i ≤ K.length l, K.atStep l i = H.atStep m i) ∧
                   (∀ i < K.length l, K.edge l i = H.edge m i)

/-- Section 8.4. The four ends of the first and last rows in perimeter order. -/
def corners (h : ℕ) : Fin 4 → Point :=
  ![(2,1), (2*h,1), (if h % 2 = 0 then 2*h else 2*h-1,h), (if h % 2 = 0 then 2 else 1,h)]

/-- Step 1. The condition excluding a clique minor, on the same or dual space. -/
def NoClique (U : BinarySpace E) (p : ℕ) : Prop :=
  let K : Graph (Fin p) {ij : Fin p × Fin p // ij.1 < ij.2} :=
    fun e b ↦ if b then e.val.2 else e.val.1
  ¬ CoordinateMinor U (cut K)

/-- Theorem 8.14 (Finding a rural compass with an apex), Appendix D.7, Step 1. The full
support of P(T_Q) includes the grounded vertex v₀ exactly when Q admits an odd charge. Charges
omit the v₀ coordinate of P z, and the vertices read by Q after grounding are this support
minus v₀. Vectors on Q are extended by zero to E. -/
def readsPart (T : BinarySpace E) (P : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2))
    (Q : Set E) : Set V :=
  {v | ∃ z ∈ T, support z ⊆ Q ∧ P z v ≠ 0}

/-- Step 1. Active wall vertices. The set I of ignored vertices is either
empty or the single grounded vertex, leaving its subdivision vertices intact. -/
def active (H : Wall G) (T : BinarySpace E)
    (P : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) (Q : Set E) (I : Set V) :=
  {u ∈ sites H.h | (H.owns u ∩ (readsPart T P Q \ I)).Nonempty}

/-- Step 1. Refined parts are the components of T on its nonwall coordinates. -/
def parts (H : Wall G) (T : BinarySpace E) : Set (Set E) :=
  {Q | Q ⊆ H.edgesᶜ ∧ Component T Q}

/-! ## Theorem 8.14, Step 12. Flat dividing subwalls and rural divisions -/

/-- Section 8.4. Retain only edges with both ends in D. -/
def induced (G : Graph V E) (S : Set E) (D : Set V) := {e ∈ S | Set.range (G e) ⊆ D}

/-- Section 8.4. The perimeter consists of the paths on the outside of
the brick array, incident with just one brick. -/
def Wall.perimeter (H : Wall G) :=
  ends G {e ∈ H.edges | ∃! b, e ∈ H.brick b}

/-- Section 8.4. The vertices of the compass in the graph with edge set S.
Include the perimeter and the component behind it. -/
def Wall.compass (H : Wall G) (S : Set E) :=
  H.perimeter ∪ {v | ∃ u ∈ H.vertices \ H.perimeter, Joined G S H.perimeterᶜ u v}

/-- Section 8.4. Flatness means that opposite pairs cannot be joined
in disjoint vertex sets of the compass. -/
def Wall.Flat (H : Wall G) (S : Set E) : Prop :=
  let c := H.vertex ∘ corners H.h
  ¬ ∃ D ⊆ H.compass S, ∃ D' ⊆ H.compass S, Disjoint D D' ∧
    Joined G S D (c 0) (c 2) ∧ Joined G S D' (c 1) (c 3)

/-- Section 8.4. An H-path between the strict interior of the subwall and
the exterior of its perimeter is forbidden. Only its two ends may lie on H. -/
def Dividing (K H : Wall G) (S : Set E) : Prop :=
  ∀ x ∈ K.vertices \ K.perimeter, ∀ y ∈ H.vertices \ K.vertices,
    ¬ Joined G (S \ H.edges) (H.verticesᶜ ∪ {x,y}) x y

/-- Section 8.4. A flap is a subgraph on specified vertices and edges. -/
structure Flap (G : Graph V E) where
  vertices : Set V
  edges : Set E
  incident : ends G edges ⊆ vertices

/-- Section 8.4. Nodes are corners and vertices incident with other edges
of the compass. -/
def Flap.nodes (F : Flap G) (K : Set E) (c : Fin 4 → V) :=
  F.vertices ∩ (Set.range c ∪ ends G (K \ F.edges))

/-- Section 8.4. All nodes link disjointly to corners, and any two nodes
are joined inside the flap avoiding the other nodes. -/
def Flap.Paths (F : Flap G) (D : Set V) (K : Set E) (c : Fin 4 → V) : Prop :=
  let N := F.nodes K c
  (∃ B : N → Set V, Pairwise (fun x y ↦ Disjoint (B x) (B y)) ∧
    ∀ x, B x ⊆ D ∧ ∃ j, Joined G K (B x) x.val (c j)) ∧
  ∀ x ∈ N, ∀ y ∈ N, x ≠ y → Joined G F.edges (F.vertices \ (N \ {x,y})) x y

/-- Section D.6. The four boundary points occur in the given cyclic order. -/
def Circular (c : Fin 4 → ℂ) : Prop :=
  Injective c ∧ ∃ α : Fin 4 → Set ℂ, (∀ j, TopArc (α j) (c j) (c (j+1))) ∧
    (⋃ j, α j) = Metric.sphere 0 1 ∧
    ∀ j k, j ≠ k → α j ∩ α k ⊆ ({c j,c (j+1)} ∩ {c k,c (k+1)})

/-- Section 8.4. A topological drawing of flap-node incidence in the unit
disk, with corners in perimeter order. The two vertex types are the flaps
and the union of their node sets. -/
def RuralDrawing {I : Type} (N : I → Set V) (c : Fin 4 → V) : Prop :=
  let nodes := ⋃ i, N i
  let B : Graph (I ⊕ ↥nodes) {z : I × ↥nodes // z.2.val ∈ N z.1} :=
    fun z b ↦ if b then Sum.inr z.val.2 else Sum.inl z.val.1
  ∃ (hc : ∀ i, c i ∈ nodes), ∃ v C, TopDrawing B v C ∧
    Set.range v ⊆ Metric.closedBall 0 1 ∧ (∀ e, C e ⊆ Metric.closedBall 0 1) ∧
    Circular (fun i ↦ v (.inr ⟨c i,hc i⟩))

/-- Section 8.4 and Claim 10(d). A rural division covers the compass, has
edge-disjoint flaps with distinct node sets of size at most three, and has
the prescribed linkages and incidence drawing. -/
def Rural (G : Graph V E) (D : Set V) (K : Set E) (c : Fin 4 → V) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (F : I → Flap G),
    let N := fun i ↦ (F i).nodes K c
    (⋃ i, (F i).vertices) = D ∧ (⋃ i, (F i).edges) = K ∧
    Pairwise (fun i j ↦ Disjoint (F i).edges (F j).edges ∧
      (F i).vertices ∩ (F j).vertices = N i ∩ N j ∧ N i ≠ N j) ∧
    (∀ i, (N i).ncard ≤ 3 ∧ ((F i).edges.Nonempty ∨
      ∃ v ∈ (F i).vertices, ∀ j, i ≠ j → v ∉ (F j).vertices) ∧ (F i).Paths D K c) ∧
    RuralDrawing N c

end GroupOptimization.DeltaModularIP.PlaneWall

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

open PlaneWall (Sphere)

variable {G : Graph U E}

/-- Lemma 8.6 (Regular patches). Diameter in the maximum norm. -/
def diameterAtMost (S : Set (Point r)) (a : ℕ) :=
  ∀ u ∈ S, ∀ v ∈ S, wallDist u v ≤ a

/-- Lemma 8.6(2) (Regular patches). J consists of outgoing paths and all parts active on S. -/
def patchElements (H : Wall G r) {T : BinarySpace F} (P : T →ₗ[ZMod 2] Bits U)
    (Q : Set (Set F)) (S : Square r) : Set (E ⊕ F) :=
  {x | (∃ e : ↥(H.omittedᶜ), e.val.val.1 ∈ S.points ∧ x ∈ Sum.inl '' Set.range (H.route e).e) ∨
    ∃ q ∈ Q, (active H P q ∅ ∩ S.points).Nonempty ∧ x ∈ Sum.inr '' q}

/-- Lemma 8.6 (Regular patches), Theorem 8.7 (Regular square) and Theorem 8.14
(Finding a rural compass with an apex). Ignore only the vertex of o for the diameter bound.
The regular projection still includes every part active on S. -/
def regularOn (H : Wall G r) {T : BinarySpace F} (P : T →ₗ[ZMod 2] Bits U)
    (V : BinarySpace (E ⊕ F)) (Q : Set (Set F)) (S : Square r) (o : Point r) (a : ℕ) :=
  (∀ q ∈ Q, (active H P q ∅ ∩ S.points).Nonempty →
    diameterAtMost (active H P q {H.vertex o}) a) ∧ Regular (proj V (patchElements H P Q S))

/-- Lemma 8.6 (Regular patches). The corners are the ends of the bottom and top rows. -/
def corner (p : Point r) :=
  p.val = (2,1) ∨ p.val = (2*r,1) ∨ p.val = (if Even r then 2 else 1,r) ∨
    p.val = (if Even r then 2*r else 2*r-1,r)

/-- Section 8.4. The sides of a wall zigzag along the first and last two columns. -/
def Wall.rim (H : Wall G r) : Set U :=
  let border := fun p : Point r ↦ p.val.2 = 1 ∨ p.val.2 = r ∨
    p.val.1 ≤ 2 ∨ 2*r ≤ p.val.1+1
  H.vertex '' {p | border p} ∪
    {v | ∃ e : ↥(H.omittedᶜ), v ∈ (H.route e).internal ∧
      let x := e.val.val.1.val
      let y := e.val.val.2.val
      (x.2 = y.2 ∧ (x.2 = 1 ∨ x.2 = r)) ∨ y.1 ≤ 2 ∨ 2*r ≤ x.1+1}

/-- Section 8.4. List the four corners around the perimeter. -/
def Wall.corners (H : Wall G r) (c : Fin 4 → U) :=
  ∀ i, ∃ p, c i = H.vertex p ∧ p.val =
    ![(2,1),(2*r,1),(if Even r then 2*r else 2*r-1,r),(if Even r then 2 else 1,r)] i

/-- Section 8.4. An h-wall has order h+1 and no omissions. -/
def fullWall (H : Wall G (h+1)) := 2 ≤ h ∧ Even h ∧ H.omitted = ∅

/-- Section 8.4. Subwalls inherit the paths and the translated wall coordinates. -/
def subwall (H : Wall G r) (W : Wall G (h+1)) :=
  fullWall W ∧ ∃ a b : ℕ, Even a ∧ Even b ∧ a+2*(h+1) ≤ 2*r ∧ b+h+1 ≤ r ∧
    (∀ p, ∃ q, q.val = (p.val.1+a,p.val.2+b) ∧ W.vertex p = H.vertex q) ∧
    ∀ e, ∃ f, W.route e = H.route f

/-- Section 8.4. Edges induced by a vertex set. -/
def Graph.induced (G : Graph U E) (S : Set U) := {e | G.tail e ∈ S ∧ G.head e ∈ S}

/-- Section 8.4. The perimeter together with the component inside it in the
ambient graph with allowed edges A. -/
def Wall.compass (H : Wall G r) (A : Set E) :=
  H.rim ∪ {v | ∃ u ∈ H.vertices \ H.rim, G.reaches H.rimᶜ A u v}

/-- Section 8.4. A cross consists of disjoint paths between opposite corners. -/
def Wall.flat (H : Wall G r) (A : Set E) :=
  ¬ ∃ (c : Fin 4 → U) (P Q : Path G), H.corners c ∧ P.between (c 0) (c 2) ∧
    Q.between (c 1) (c 3) ∧ Disjoint (Set.range P.v) (Set.range Q.v) ∧
    Set.range P.v ∪ Set.range Q.v ⊆ H.compass A ∧ Set.range P.e ∪ Set.range Q.e ⊆ A

/-- Section 8.4. No H-path crosses the subwall perimeter. -/
def dividing (H : Wall G r) (W : Wall G (h+1)) (A : Set E) :=
  ¬ ∃ P : Path G, P.v 0 ∈ W.vertices \ W.rim ∧ P.v (Fin.last _) ∈ H.vertices \ W.vertices ∧
    Disjoint P.internal H.vertices ∧ Set.range P.e ⊆ A \ H.steps

/-- Theorem 8.8 (Walls or bounded branch-width). Vertices of the graph incident with an edge on
each shore. -/
def middle (G : Graph U E) (S : Set E) : Set U :=
  (G.tail '' S ∪ G.head '' S) ∩ (G.tail '' Sᶜ ∪ G.head '' Sᶜ)

/-- Theorem 8.8 (Walls or bounded branch-width). Root the decomposition tree at a subdivided edge.
Each fork
below the root has degree three, and the leaves partition the edge labels. -/
inductive BranchTree (G : Graph U E) (w : ℕ) : Set E → Prop where
  | leaf (e : E) (width : (middle G {e}).ncard ≤ w) : BranchTree G w {e}
  | fork {S T} (apart : Disjoint S T) (left : BranchTree G w S) (right : BranchTree G w T)
      (width : (middle G (S ∪ T)).ncard ≤ w) : BranchTree G w (S ∪ T)

/-- Lemma 8.11 (Jordan curves and crosscuts). A simple closed curve is a copy of the unit circle. -/
def Curve (C : Set Sphere) := Nonempty (↥C ≃ₜ ↥(Metric.sphere (0 : ℂ) 1))

/-- Lemma 8.11 (Jordan curves and crosscuts). An arc with the two specified ends, in either
parametrization. -/
def Arc (A : Set Sphere) (x y : Sphere) :=
  ∃ f : unitInterval ≃ₜ ↥A, (f 0).val = x ∧ (f 1).val = y

/-- Section 8.4. A polygonal arc or curve is a finite union of plane segments.
The arc or curve condition separately imposes simplicity. -/
def Polygonal (A : Set Sphere) :=
  ∃ (s : Finset (ℂ × ℂ)), A = ⋃ p ∈ s, (fun z : ℂ ↦ (z : Sphere)) '' segment ℝ p.1 p.2

/-- Section 8.4. Components of a set in the sphere. -/
def components (A : Set Sphere) := {B | ∃ x ∈ A, B = connectedComponentIn A x}

/-- Section 8.4. A polygonal disk, specified by its bounding curve and chosen side. -/
def ClosedDisk (D : Set Sphere) :=
  ∃ C S, Curve C ∧ Polygonal C ∧ S ∈ components Cᶜ ∧ D = closure S

/-- Section 8.4. The complementary closed annulus. -/
def annulus (D₁ D₂ : Set Sphere) := (interior D₁ ∪ interior D₂)ᶜ

/-- Section 8.4. Consecutive arcs of a circular list only meet at common ends. -/
def Circular (C : Set Sphere) (v : Fin (n+1) → Sphere) :=
  Injective v ∧ Set.range v ⊆ C ∧ (n+1 ≤ 2 ∨ ∃ A : Fin (n+1) → Set Sphere,
    (∀ i, Arc (A i) (v i) (v (next n i))) ∧ (⋃ i, A i) = C ∧
    ∀ i j, i ≠ j → A i ∩ A j ⊆ {v i, v (next n i)} ∩ {v j, v (next n j)})

/-- Section 8.4. A topological drawing permits loops and parallel edges. -/
structure Drawing (G : Graph U E) where
  atV : U ↪ Sphere
  edge : E → Set Sphere
  shape : ∀ e, if G.tail e = G.head e then Curve (edge e) ∧ atV (G.tail e) ∈ edge e
    else Arc (edge e) (atV (G.tail e)) (atV (G.head e))
  vertices : ∀ e v, atV v ∈ edge e → v = G.tail e ∨ v = G.head e
  intersections : ∀ e f, e ≠ f → edge e ∩ edge f ⊆ Set.range atV

/-- Section 8.4. All the points of a drawing, including isolated vertices. -/
def Drawing.image (D : Drawing G) := Set.range D.atV ∪ ⋃ e, D.edge e

/-- Section 8.4. Piecewise linear drawing in the plane. -/
def Drawing.polygonal (D : Drawing G) :=
  (∀ v, ∃ z : ℂ, D.atV v = (z : Sphere)) ∧ ∀ e, Polygonal (D.edge e)

/-- Lemma 8.3 (Connected sets at marked clusters). A simple plane graph has no parallel edges or
loops. -/
def SimplePlane (G : Graph U E) :=
  (∀ e, G.tail e ≠ G.head e) ∧ (∀ e f, G.joins f (G.tail e) (G.head e) → e = f) ∧
    ∃ D : Drawing G, D.polygonal

/-- Section 8.4. Flaps are given by their vertices and edges in the compass. -/
structure Flaps (U E : Type) where
  count : ℕ
  verts : Fin count → Set U
  edges : Fin count → Set E

/-- Section 8.4. Nodes are corners and vertices incident with other edges. -/
def Flaps.nodes (D : Flaps U E) (G : Graph U E) (c : Fin 4 → U) (i : Fin D.count) :=
  D.verts i ∩ (Set.range c ∪ G.tail '' (D.edges i)ᶜ ∪ G.head '' (D.edges i)ᶜ)

/-- Section 8.4. A division of the whole compass G, including its linkage conditions. -/
def division (G : Graph U E) (c : Fin 4 → U) (D : Flaps U E) :=
  let N := D.nodes G c
  (⋃ i, D.verts i) = Set.univ ∧ (⋃ i, D.edges i) = Set.univ ∧
  Pairwise (Disjoint on D.edges) ∧ Injective N ∧
  (∀ i j, i ≠ j → D.verts i ∩ D.verts j = N i ∩ N j) ∧
  ∀ i, D.edges i ⊆ G.induced (D.verts i) ∧ (N i).ncard ≤ 3 ∧
    ((D.edges i).Nonempty ∨ ∃ v ∈ D.verts i, ∀ j, j ≠ i → v ∉ D.verts j) ∧
    (∃ P : ↥(N i) → Path G, Pairwise (fun x y ↦ Disjoint (Set.range (P x).v) (Set.range (P y).v)) ∧
      ∀ x, ∃ j, (P x).between x.val (c j)) ∧
    ∀ x ∈ N i, ∀ y ∈ N i, x ≠ y → ∃ P : Path G, P.between x y ∧
      Set.range P.e ⊆ D.edges i ∧ Disjoint P.internal (N i)

/-- Section 8.4. The two vertex classes are the flaps and their nodes.
An edge is indexed by a flap and one of its nodes. -/
def incidence (N : I → Set U) : Graph (I ⊕ ↥(⋃ i, N i)) {p : I × U // p.2 ∈ N p.1} :=
  ⟨fun p ↦ .inl p.val.1, fun p ↦ .inr ⟨p.val.2, Set.mem_iUnion.mpr ⟨_,p.property⟩⟩⟩

/-- Section 8.4. A rural division admits a topological drawing of its incidence
graph in the unit disk with the four corners in perimeter order. -/
def rural (G : Graph U E) (c : Fin 4 → U) (D : Flaps U E) :=
  division G c D ∧ ∃ (hc : ∀ j, c j ∈ ⋃ i, D.nodes G c i) (L : Drawing (incidence (D.nodes G c))),
    L.image ⊆ (fun z : ℂ ↦ (z : Sphere)) '' Metric.closedBall 0 1 ∧
    Circular ((fun z : ℂ ↦ (z : Sphere)) '' Metric.sphere 0 1)
      (fun i ↦ L.atV (.inr ⟨c i,hc i⟩))

/-- Theorem 8.9 (Flat dividing subwalls (Robertson and Seymour)). The second outcome after deleting
X and restoring the original wall. -/
def flatFamily (H : Wall G r) (p t h : ℕ) (X : Set U) (W : Fin t → Wall G (h+1)) :=
  let allowed := G.induced Xᶜ ∪ H.steps
  X.ncard < p.choose 2 ∧ Pairwise (fun i j ↦ Disjoint (W i).vertices (W j).vertices) ∧
    ∀ i, subwall H (W i) ∧ Disjoint X (W i).vertices ∧
      (W i).flat allowed ∧ dividing H (W i) allowed

/-- Definition 8.13 (Rural compass with an apex). The graph G itself is the compass of H. It may be
taken
as the ambient graph when the rest of the original graph is forgotten. -/
def isCompass (H : Wall G (h+1)) :=
  fullWall H ∧ H.compass Set.univ = Set.univ

/-- Definitions 8.13 and 8.15. Free potentials, edge differences and extra
readings modulo an arbitrary subspace. The equivalence labels all elements. -/
def extraReadings {X : Type} (V : BinarySpace X) (G : Graph U E) (B : Set U)
    (label : E ⊕ F ≃ X) :=
  ∃ (M : Bits U →ₗ[ZMod 2] Bits F) (V₀ : BinarySpace F),
    (∀ a b, Set.EqOn a b B → M a = M b) ∧ (∀ c, M (fun _ ↦ c) = 0) ∧
    ∀ x, x ∈ V ↔ ∃ a, (∀ e, x (label (.inl e)) = G.gradient (ZMod 2) a e) ∧
      (fun f ↦ x (label (.inr f)) - M a f) ∈ V₀

/-- Definition 8.13 (Rural compass with an apex). Adjoin the new apex none and one edge to each
listed endpoint. -/
def addApex (G : Graph U E) (v : I → U) : Graph (Option U) (E ⊕ I) :=
  ⟨Sum.elim (some ∘ G.tail) (fun _ ↦ none), Sum.elim (some ∘ G.head) (some ∘ v)⟩

/-- Definition 8.13 (Rural compass with an apex). The compass has a rural division,
and extra readings depend only on its perimeter and the new apex. -/
def RuralCompass {X : Type} (V : BinarySpace X) (h : ℕ) :=
  ∃ (U E I F : Type) (_ : Fintype U) (_ : Fintype E) (_ : Fintype I) (_ : Fintype F)
      (G : Graph U E) (H : Wall G (h+1)) (c : Fin 4 → U) (D : Flaps U E)
      (v : I → U) (label : (E ⊕ I) ⊕ F ≃ X),
    isCompass H ∧ H.corners c ∧ rural G c D ∧
    extraReadings V (addApex G v) (insert none (some '' H.rim)) label

/-- Theorem 8.14 (Finding a rural compass with an apex), Appendix D.7, Step 1.
The witnesses of `nearWall V b α r t` fix the subdivision, labels, readings, original
parts, square and grounded wall vertex for one input before choosing a subsequence. -/
structure ApexInput {X : Type} (V : BinarySpace X) (b α r t : ℕ) where
  U : Type
  E : Type
  F : Type
  [finiteU : Fintype U]
  [finiteE : Fintype E]
  [finiteF : Fintype F]
  G : Graph U E
  H : Wall G r
  label : E ⊕ F ≃ X
  R : Readings (ZMod 2) U F
  W : BinarySpace (E ⊕ F)
  Q : Set (Set F)
  S : Square r
  v : Point r
  whole : H.whole
  omitted : H.omitted.ncard ≤ α
  attached : Attached G R W
  close : dist (V.map (read (ZMod 2) label)) W ≤ b
  parts : Parts R.T Q
  side : S.side = t
  position : S.points ⊆ central r 100
  avoids : ∀ e ∈ H.omitted, e.val.1 ∉ S.points ∧ e.val.2 ∉ S.points
  nearCorner : ∃ c, corner c ∧ wallDist v c ≤ α
  regular : regularOn H R.P W Q S v α

namespace ApexInput
attribute [scoped instance] finiteU finiteE finiteF
end ApexInput

/-- Theorem 8.14 (Finding a rural compass with an apex). The space V lies within distance b
of the attached space on a wall of order r. The central square has side t and contains no end
of an omitted path. At most α whole paths are omitted, the grounded vertex lies within α of
a corner, and each active part has active diameter at most α after ignoring the grounded
vertex itself. Internal vertices owned by that vertex still count. The projection must be regular. It retains
every subedge of each subdivided path whose initial wall vertex belongs to the square,
together with every coordinate of every part active on the square. -/
def nearWall {X : Type} (V : BinarySpace X) (b α r t : ℕ) :=
  Nonempty (ApexInput V b α r t)

/-- Theorems 8.14 and 8.16. All device complements are eventually wide,
including the vacuous case of a compression with no devices. -/
def wideComplements {X Y : ℕ → Type} [∀ i, Finite (X i)]
    (V : ∀ i, BinarySpace (X i)) (D : ∀ i, Compression (X i) (Y i)) :=
  ∀ w : ℕ, ∀ᶠ i in atTop, ∀ j, w ≤ branchWidth (proj (V i) {e | (D i).tag e ≠ some j})

/-- Definition 8.15 (Deep disks and apex grids with levels) and Lemma D.55 (Contracting edges of
disjoint cycles). The vertex and edge lists for a specified cyclic
successor. An edge joins its vertex to the next vertex in either orientation. -/
structure CycleLists (G : Graph U E) (n : ℕ) (succ : Fin n → Fin n) where
  v : Fin n ↪ U
  e : Fin n ↪ E
  joins : ∀ i, G.joins (e i) (v i) (v (succ i))

/-- Definition 8.15 (Deep disks and apex grids with levels). Index the nonempty cycle by its last
position, allowing a loop
or two parallel edges. -/
structure Cycle (G : Graph U E) where
  last : ℕ
  lists : CycleLists G (last + 1) (next last)

/-- Definition 8.15 (Deep disks and apex grids with levels). The distinct vertices of
the cycle in cyclic order, with the starting vertex listed just once. -/
abbrev Cycle.v (C : Cycle G) := C.lists.v

/-- Definition 8.15 (Deep disks and apex grids with levels). The distinct edges in
traversal order. Their labels distinguish the two edges of a cycle of length two. -/
abbrev Cycle.e (C : Cycle G) := C.lists.e

/-- Definition 8.15 (Deep disks and apex grids with levels). Edge i joins vertex i
to its cyclic successor in either orientation, including the last step back to vertex zero. -/
abbrev Cycle.joins (C : Cycle G) := C.lists.joins

/-- Definition 8.15 (Deep disks and apex grids with levels). The curve traced by a drawn cycle. -/
def Cycle.trace (C : Cycle G) (L : Drawing G) := ⋃ i, L.edge (C.e i)

/-- Definition 8.15(1) (Deep disks and apex grids with levels). Nested cycles in the interior
of a polygonal disk. The closed sides away from the rim are listed as D'. -/
def diskCycles (L : Drawing G) (D : Set Sphere) (rim : Cycle G)
    (C : Fin (n+1) → Cycle G) (D' : Fin (n+1) → Set Sphere) :=
  ClosedDisk D ∧ L.polygonal ∧ L.image ⊆ D ∧ rim.trace L = frontier D ∧
  Pairwise (fun i j ↦ Disjoint (Set.range (C i).v) (Set.range (C j).v)) ∧
  (∀ i, 2 ≤ (C i).last+1 ∧ Disjoint (Set.range (C i).v) (Set.range rim.v) ∧
    ∃ S ∈ components ((C i).trace L)ᶜ, Disjoint S (frontier D) ∧ D' i = closure S) ∧
  ∀ i : Fin n, D' i.castSucc ⊆ interior (D' i.succ)

/-- Definition 8.15(1) (Deep disk of depth n). The inside is exactly the edges in
the closed disk of the input cycle. Extra readings use rim potentials. -/
def DeepDisk {X : Type} (V : BinarySpace X) (inside : Set X) (n : ℕ) :=
  1 ≤ n ∧ ∃ (U E F : Type) (_ : Fintype U) (_ : Fintype E) (_ : Fintype F)
      (G : Graph U E) (L : Drawing G) (D : Set Sphere) (rim : Cycle G)
      (C : Fin (n+1) → Cycle G) (D' : Fin (n+1) → Set Sphere) (label : E ⊕ F ≃ X),
    G.connected Set.univ Set.univ ∧ diskCycles L D rim C D' ∧
    inside = (fun e ↦ label (.inl e)) '' {e | L.edge e ⊆ D' 0} ∧
    extraReadings V G (Set.range rim.v) label

/-- Definition 8.15(2) (Deep disks and apex grids with levels). Ordinary outside vertices have
levels. Interior levels are nonempty and connected. Only apex edges may jump a level. -/
def levels (G : Graph U E) (A : Set E) (outside B : Set U) (o : U) (l : U → ℕ) (n : ℕ) :=
  B.Nonempty ∧ o ∉ B ∧ (∀ x ∈ outside \ {o}, l x ≤ 3*n ∧ (x ∈ B ↔ l x = 3*n)) ∧
  (∀ i, 1 ≤ i → i < 3*n → G.connected {x ∈ outside \ {o} | l x = i} Aᶜ) ∧
  ∀ e ∉ A, G.tail e ≠ o → G.head e ≠ o → Nat.dist (l (G.tail e)) (l (G.head e)) ≤ 1

/-- Definition 8.15(2) (Deep disks and apex grids with levels). Contract C by choosing one
representative per component. Outside vertices stay distinct. Unused inside edges may be deleted. -/
def contracted (G : Graph U E) (C : Set E) (outside : Set U) (f : U → U) :=
  (∀ x ∈ outside, f x = x) ∧ (∀ x, f (f x) = f x) ∧
  ∀ x y, f x = f y ↔ G.reaches Set.univ C x y

/-- Definition 8.15(2) (Deep disks and apex grids with levels). In the contracted graph, an
inside grid of side m+1 has apex edges and disjoint ordinary paths to its top row. -/
def apexMinor (G : Graph U E) (A : Set E) (outside : Set U) (o : U) (l : U → ℕ) (m : ℕ) :=
  ∃ C ⊆ A, ∃ f, contracted G C outside f ∧
    let H : Graph U E := ⟨f ∘ G.tail, f ∘ G.head⟩
    ∃ (v : GridPoint m ↪ U) (e : GridEdge m ↪ E) (P : Fin (m+1) → Path H),
      Disjoint (Set.range v) outside ∧ Set.range v ⊆ Set.range f ∧
      (∀ i, e i ∈ A \ C ∧ H.joins (e i) (v ((grid m).tail i)) (v ((grid m).head i))) ∧
      (∀ i, ∃ a ∈ A \ C, H.joins a o (v (i,0))) ∧
      Pairwise (fun i j ↦ Disjoint (Set.range (P i).v) (Set.range (P j).v)) ∧
      ∀ i, (P i).v 0 ∈ outside ∧ l ((P i).v 0) = 2*(m+1) ∧
        (P i).v (Fin.last _) = v (i,0) ∧ o ∉ Set.range (P i).v ∧
        Set.range (P i).v ∩ Set.range v = {v (i,0)} ∧
        ∀ a ∈ Set.range (P i).e, a ∈ A \ C ∨
          (a ∉ A ∧ 2*(m+1) ≤ l (G.tail a) ∧ 2*(m+1) ≤ l (G.head a))

/-- Definition 8.15(2) (Apex grid with 3n levels). The two graphs intersect
in B and the apex. Only level zero and the apex contribute extra readings. -/
def ApexGrid {X : Type} (V : BinarySpace X) (inside : Set X) (n : ℕ) :=
  ∃ (m : ℕ) (U E F : Type) (_ : Fintype U) (_ : Fintype E) (_ : Fintype F)
      (G : Graph U E) (A : Set E) (L R B : Set U) (o : U) (l : U → ℕ)
      (label : E ⊕ F ≃ X),
    n = m+1 ∧ L ∪ R = Set.univ ∧ L ∩ R = insert o B ∧
    A ⊆ G.induced L ∧ Aᶜ ⊆ G.induced R ∧ levels G A R B o l n ∧
    apexMinor G A R o l m ∧ inside = (fun e ↦ label (.inl e)) '' A ∧
    extraReadings V G (insert o {x ∈ R | l x = 0}) label

end GroupOptimization.DeltaModularIP.Disk

namespace GroupOptimization.DeltaModularIP.Deep

open scoped Classical Sym2

variable {α β ι : Type} {G : Graph α β}

/-- Section 8.4. A path lists its distinct vertices in order and specifies which edge
joins each successive pair. The path of length zero still has one vertex. -/
structure GraphPath (G : Graph α β) where
  length : ℕ
  vertex : Fin (length + 1) ↪ α
  edge : Fin length → β
  mem : ∀ i, vertex i ∈ G.vertexSet
  follows : ∀ i, G.IsLink (edge i) (vertex i.castSucc) (vertex i.succ)

/-- Section 8.4. First vertex of a path. -/
def GraphPath.first (P : GraphPath G) := P.vertex 0

/-- Section 8.4. Last vertex of a path. -/
def GraphPath.last (P : GraphPath G) := P.vertex (Fin.last P.length)

/-- Section 8.4. The vertices of a path, including both ends. -/
def GraphPath.vertices (P : GraphPath G) := Set.range P.vertex

/-- Section 8.4. Inner vertices of a path. -/
def GraphPath.inner (P : GraphPath G) := P.vertices \ {P.first, P.last}

/-- Section 8.4. A path lies in a subgraph if all its vertices and edges do. -/
def GraphPath.LiesIn (P : GraphPath G) (A : Graph α β) : Prop :=
  P.vertices ⊆ A.vertexSet ∧ Set.range P.edge ⊆ A.edgeSet

/-- Section 8.4. A connected graph is nonempty and joins any two vertices by a path. -/
def Connected (G : Graph α β) : Prop :=
  G.vertexSet.Nonempty ∧ ∀ x ∈ G.vertexSet, ∀ y ∈ G.vertexSet,
    ∃ P : GraphPath G, P.first = x ∧ P.last = y

/-- Section 8.4. Coordinates of the elementary wall after deleting two opposite corners. -/
def wallPoints (h : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 ≤ 2 * h + 1 ∧ p.2 ≤ h ∧ p ≠ (0, 0) ∧ p ≠ (2 * h + 1, h)}

/-- Section 8.4. Enumerate each wall edge once, to the right or upwards. -/
structure WallEdge (h : ℕ) where
  p : ℕ × ℕ
  q : ℕ × ℕ
  start : p ∈ wallPoints h
  finish : q ∈ wallPoints h
  step : q = (p.1 + 1, p.2) ∨ (q = (p.1, p.2 + 1) ∧ Odd (p.1 + p.2))

/-- Section 8.4. The perimeter follows the bottom and top rows and the zigzags
in the first and last pairs of columns. -/
def WallEdge.OnPerimeter {h : ℕ} (e : WallEdge h) : Prop :=
  (e.p.2 = e.q.2 ∧ (e.p.2 = 0 ∨ e.p.2 = h)) ∨ e.q.1 ≤ 1 ∨ 2 * h ≤ e.p.1

/-- Section 8.4. The identification of an h-wall in K. The paths replacing its edges
are internally disjoint and meet the original vertices only at their ends. -/
structure Wall (K : Graph α β) where
  h : ℕ
  even : Even h
  height : 2 ≤ h
  point : ℕ × ℕ → α
  distinct : Set.InjOn point (wallPoints h)
  path : WallEdge h → GraphPath K
  ends : ∀ e, (path e).first = point e.p ∧ (path e).last = point e.q
  internal : ∀ e, Disjoint (path e).inner (point '' wallPoints h)
  separate : Pairwise fun e f ↦ Disjoint (path e).inner (path f).inner

/-- Section 8.4. The vertices of the perimeter C, including subdivision vertices. -/
def Wall.C (H : Wall G) : Set α := ⋃ e : WallEdge H.h, ⋃ _ : e.OnPerimeter, (H.path e).vertices

/-- Section 8.4. The four corners in perimeter order. -/
def Wall.corner (H : Wall G) : Fin 4 → α :=
  ![H.point (1, 0), H.point (2 * H.h + 1, 0), H.point (2 * H.h, H.h), H.point (0, H.h)]

/-- Section 8.4. The compass and its proposed flaps. One may take K itself as the
ambient graph precisely when deleting C leaves the single component off the perimeter. -/
structure Compass (α β ι : Type) where
  K : Graph α β
  finiteVertices : K.vertexSet.Finite
  finiteEdges : K.edgeSet.Finite
  H : Wall K
  component : Connected (K.deleteVerts H.C)
  flap : ι → Graph α β

/-- Section 8.4. The nodes of a flap are its corners and its vertices incident with
a compass edge outside the flap. -/
def Compass.nd (R : Compass α β ι) (A : ι) : Set α :=
  {x ∈ (R.flap A).vertexSet | x ∈ Set.range R.H.corner ∨
    ∃ e ∉ (R.flap A).edgeSet, R.K.Inc e x}

/-- Appendix D.8. All nodes of the division. -/
def Compass.nodes (R : Compass α β ι) : Set α := ⋃ A, R.nd A

/-- Section 8.4. A labelled multigraph specified by its vertices, allowed edge labels
and unordered pairs of ends. Only pairs in the vertex set are retained. -/
def graphOn (V : Set α) (allowed : β → Prop) (ends : β → Sym2 α) : Graph α β where
  vertexSet := V
  IsLink e x y := x ∈ V ∧ y ∈ V ∧ allowed e ∧ ends e = s(x, y)
  isLink_symm := by
    intro e _
    exact ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y u v h h'
    exact (Sym2.eq_iff.mp (h.2.2.2.symm.trans h'.2.2.2)).imp And.left And.left
  left_mem_of_isLink := fun _ _ _ h ↦ h.1

/-- Section 8.4. The bipartite incidence graph K̃ has one edge for each node of each flap. -/
def Compass.incidence (R : Compass α β ι) : Graph (ι ⊕ α) (ι × α) :=
  graphOn (Set.range Sum.inl ∪ Sum.inr '' R.nodes) (fun e ↦ e.2 ∈ R.nd e.1)
    (fun e ↦ s(Sum.inl e.1, Sum.inr e.2))

/-- Section 8.4 and Appendix D.6. A topological drawing of a loopless graph in the
plane. Edges are arcs, and the only permitted intersections are common ends. -/
structure Drawing (G : Graph α β) where
  point : α → ℂ
  arc : β → Set ℂ
  distinct : Set.InjOn point G.vertexSet
  joins : ∀ e x y, G.IsLink e x y →
    ∃ p : Path (point x) (point y), Function.Injective p ∧ Set.range p = arc e
  avoids : ∀ e ∈ G.edgeSet, ∀ x ∈ G.vertexSet, point x ∈ arc e → G.Inc e x
  meets : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → ∀ z ∈ arc e ∩ arc f,
    ∃ x, G.Inc e x ∧ G.Inc f x ∧ point x = z

/-- Section 8.4. In a polygonal drawing each arc is a chain of segments between its
ends. Successive segments meet only in their common end and all other pairs miss. -/
def Drawing.Polygonal (D : Drawing G) : Prop :=
  ∀ e x y, G.IsLink e x y → ∃ (n : ℕ) (p : Fin (n + 1) ↪ ℂ),
    let piece := fun i : Fin n ↦ segment ℝ (p i.castSucc) (p i.succ)
    1 ≤ n ∧ p 0 = D.point x ∧ p (Fin.last n) = D.point y ∧ D.arc e = (⋃ i, piece i) ∧
    ∀ i j, i < j → piece i ∩ piece j = if i.val + 1 = j.val then {p i.succ} else ∅

/-- Section 8.4 and Lemma D.20 (Local redrawing). Counterclockwise angle from ray yx to ray yz in
[0,2π). -/
def angle (y x z : ℂ) : ℝ :=
  let a := Complex.arg ((z - y) / (x - y))
  if a < 0 then a + 2 * Real.pi else a

/-- Section 8.4. The incidence graph is drawn in a closed disk with the corners on
its boundary in perimeter order. Use the disk homeomorphism and choose its orientation. -/
def Compass.InDisk (R : Compass α β ι) : Prop :=
  ∃ D : Drawing R.incidence,
    (∀ x ∈ R.incidence.vertexSet, ‖D.point x‖ ≤ 1) ∧
    (∀ e ∈ R.incidence.edgeSet, D.arc e ⊆ Metric.closedBall 0 1) ∧
    let c := fun i ↦ D.point (.inr (R.H.corner i))
    (∀ i, ‖c i‖ = 1) ∧ StrictMono (fun i ↦ angle 0 (c 0) (c i))

/-- Section 8.4. All requirements on a rural division, including the disjoint paths
to the corners and the paths within a flap avoiding its other nodes. -/
structure Compass.Rural (R : Compass α β ι) : Prop where
  subgraph : ∀ A, R.flap A ≤ R.K
  vertices : R.K.vertexSet ⊆ ⋃ A, (R.flap A).vertexSet
  edges : R.K.edgeSet ⊆ ⋃ A, (R.flap A).edgeSet
  separate : Pairwise fun A B ↦ Disjoint (R.flap A).edgeSet (R.flap B).edgeSet
  meet : ∀ A B, A ≠ B → (R.flap A).vertexSet ∩ (R.flap B).vertexSet = R.nd A ∩ R.nd B
  different : Function.Injective R.nd
  small : ∀ A, (R.nd A).ncard ≤ 3
  exclusive : ∀ A, (R.flap A).edgeSet.Nonempty ∨
    ∃ x ∈ (R.flap A).vertexSet, ∀ B, B ≠ A → x ∉ (R.flap B).vertexSet
  toCorners : ∀ A, ∃ P : R.nd A → GraphPath R.K,
    (∀ x, (P x).first = x.val ∧ (P x).last ∈ Set.range R.H.corner) ∧
    Pairwise fun x y ↦ Disjoint (P x).vertices (P y).vertices
  within : ∀ A, ∀ x ∈ R.nd A, ∀ y ∈ R.nd A, x ≠ y →
    ∃ P : GraphPath (R.flap A), P.first = x ∧ P.last = y ∧ Disjoint P.inner (R.nd A)
  drawing : R.InDisk

/-- Definition 8.13 (Rural compass with an apex). A rural compass with an apex. Number the new
edges and extra
elements separately. The apex is `none`, and `some x` is the ordinary vertex x.
Potential values off K are immaterial. The three coordinate blocks are the edges
of K, the apex edges and the extra elements. -/
structure RuralCompass (α β ι : Type) extends Compass α β ι where
  rural : toCompass.Rural
  apexEdges : ℕ
  apexEnd : Fin apexEdges → ↥K.vertexSet
  extras : ℕ
  M : (Option α → ZMod 2) →ₗ[ZMod 2] (Fin extras → ZMod 2)
  reads : ∀ a b : Option α → ZMod 2, a none = b none →
    (∀ x ∈ H.C, a (some x) = b (some x)) → M a = M b
  constants : ∀ c, M (fun _ ↦ c) = 0
  VF : BinarySpace (Fin extras)
  V : BinarySpace (↥K.edgeSet ⊕ Fin apexEdges ⊕ Fin extras)
  space : ∀ v, v ∈ V ↔ ∃ (a : Option α → ZMod 2) (z : Fin extras → ZMod 2), z ∈ VF ∧
    (∀ e : K.edgeSet, ∀ x y, K.IsLink e.val x y → v (.inl e) = a (some x) - a (some y)) ∧
    (∀ e, v (.inr (.inl e)) = a none - a (some (apexEnd e).val)) ∧
    (∀ f, v (.inr (.inr f)) = M a f + z f)

/-- Lemma D.18(2) (Flaps and nodes). Up to and including position i all vertices and traversed edges
belong to A, and no earlier vertex is a node. -/
def GraphPath.UpTo (P : GraphPath G) (A : Graph α β) (N : Set α) (i : Fin (P.length + 1)) :
    Prop :=
  (∀ j < i, P.vertex j ∉ N) ∧ (∀ j ≤ i, P.vertex j ∈ A.vertexSet) ∧
    ∀ j : Fin P.length, j.castSucc < i → P.edge j ∈ A.edgeSet

/-- Appendix D.8. An edge of K̂ is labelled by the flap to which it belongs and
the unordered pair of its ends. Parallel edges retain distinct labels. -/
abbrev NodeEdge (α ι : Type) := ι × Sym2 α

/-- Appendix D.8. The node graph puts a separate clique on the nodes of each flap. -/
def RuralCompass.nodeGraph (R : RuralCompass α β ι) : Graph α (NodeEdge α ι) :=
  graphOn R.nodes (fun e ↦ ¬ e.2.IsDiag ∧ ∀ x ∈ e.2, x ∈ R.nd e.1) Prod.snd

/-- Lemma D.19(1) (Projections and hulls). The nodes of the path in their order of occurrence. -/
def GraphPath.nodeList (P : GraphPath G) (N : Set α) : List α :=
  (List.ofFn P.vertex).filter fun x ↦ x ∈ N

/-- Lemma D.19(2) (Projections and hulls). An edge of G joins the two vertex sets. -/
def Joined (G : Graph α β) (X Y : Set α) : Prop := ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

/-- Lemma D.19(3) (Projections and hulls). Vertices of K⟨N⟩, the union of the flaps meeting N in a
node. -/
def RuralCompass.hull (R : RuralCompass α β ι) (N : Set α) : Set α :=
  ⋃ A, ⋃ _ : (R.nd A ∩ N).Nonempty, (R.flap A).vertexSet

/-- Lemma D.19(3) (Projections and hulls). Edges of the same union of flaps. -/
def RuralCompass.hullEdges (R : RuralCompass α β ι) (N : Set α) : Set β :=
  ⋃ A, ⋃ _ : (R.nd A ∩ N).Nonempty, (R.flap A).edgeSet

/-- Lemma D.20 (Local redrawing). A straight-edge drawing of a simple graph. Segments of distinct
edges may meet only at common ends, and no other vertex lies on a segment. -/
def Straight (H : SimpleGraph α) (p : α → ℂ) : Prop :=
  Function.Injective p ∧
  (∀ x y, H.Adj x y → ∀ z, p z ∈ segment ℝ (p x) (p y) → z = x ∨ z = y) ∧
  ∀ x y u v, H.Adj x y → H.Adj u v → s(x, y) ≠ s(u, v) →
    segment ℝ (p x) (p y) ∩ segment ℝ (p u) (p v) ⊆ {p x, p y} ∩ {p u, p v}

/-- Lemma D.20 (Local redrawing). Delete y and put a new vertex in each selected sector. The left
summand retains the old vertices. The right summand indexes the new ones by P. -/
def redrawn {d : ℕ} (H : SimpleGraph α) (y : α) (neighbor : Fin d → α) (P : Set (Fin d)) :
    SimpleGraph ({v // v ≠ y} ⊕ ↥P) :=
  SimpleGraph.fromRel fun u v ↦
    match u, v with
    | .inl x, .inl z => H.Adj x.val z.val
    | .inr k, .inl z => z.val = neighbor k.val ∨ z.val = neighbor (finRotate d k.val)
    | _, _ => False

/-- Appendix D.8, (D1)–(D3). A cycle is a cyclic list of distinct vertices with
distinct edges. This allows two parallel edges to form a cycle. -/
def IsCycle (Q : Graph α β) : Prop :=
  ∃ (n : ℕ) (v : Fin n ↪ α) (e : Fin n ↪ β), 0 < n ∧ Q.vertexSet = Set.range v ∧
    Q.edgeSet = Set.range e ∧ ∀ i, Q.IsLink (e i) (v i) (v (finRotate n i))

open PlaneWall (Sphere)

/-- Appendix D.8. View a vertex in the drawing on the sphere. -/
def Drawing.pos (D : Drawing G) (x : α) : Sphere := ↑(D.point x)

/-- Appendix D.8. The drawing of one edge, including its ends, on the sphere. -/
def Drawing.edge (D : Drawing G) (e : β) : Set Sphere :=
  (fun z : ℂ ↦ (z : Sphere)) '' D.arc e

/-- Appendix D.8. The drawing of a subgraph on the sphere. -/
def Drawing.image (D : Drawing G) (X : Graph α β) : Set Sphere :=
  D.pos '' X.vertexSet ∪ ⋃ e ∈ X.edgeSet, D.edge e

/-- Appendix D.8. The drawing of a path, including the case of a single vertex. -/
def Drawing.path (D : Drawing G) (P : GraphPath G) : Set Sphere :=
  D.pos '' P.vertices ∪ ⋃ i, D.edge (P.edge i)

/-- Section 8.4. A side of Q is a component of its complement in the sphere. -/
def Side (Q U : Set Sphere) : Prop :=
  ∃ z ∈ Qᶜ, U = connectedComponentIn Qᶜ z

/-- Lemma D.22 (A grid in the node graph). Grid indices use the paper's coordinates 1 through t on
both axes. -/
abbrev Index (t : ℤ) := ↥(Set.Icc (1, 1) (t, t) : Set (ℤ × ℤ))

/-- Lemma D.22 (A grid in the node graph). Index each adjacent pair once, by increasing the
changing coordinate. -/
structure GridLink (t : ℤ) where
  q : Index t
  q' : Index t
  step : q'.val = q.val + (1, 0) ∨ q'.val = q.val + (0, 1)

/-- Lemma D.22 (A grid in the node graph). The graph is nonempty and has exactly one simple path
from x to y
for each ordered pair of vertices (x, y). Simple paths have distinct vertices, so
this condition alone cannot detect loops. -/
def UniquePaths (Y : Graph α β) : Prop :=
  Y.vertexSet.Nonempty ∧
    ∀ x ∈ Y.vertexSet, ∀ y ∈ Y.vertexSet, ∃! P : GraphPath Y, P.first = x ∧ P.last = y

/-- Lemma D.22 (A grid in the node graph). A tree is nonempty, has unique simple paths and has no
loops. -/
def IsTree (Y : Graph α β) : Prop :=
  UniquePaths Y ∧ ∀ e x, ¬ Y.IsLink e x x

/-- Lemma D.22 (A grid in the node graph). An edge with one end in each of two specified subgraphs.
-/
def Between (G : Graph α β) (e : β) (X Y : Graph α β) : Prop :=
  ∃ x ∈ X.vertexSet, ∃ y ∈ Y.vertexSet, G.IsLink e x y

/-- Lemma D.22 (A grid in the node graph). The simultaneous grid models in K and K̂, with the
joining edges
chosen for every adjacent pair. The node sets of the X's are exactly the vertex
sets of the Y's. Both models avoid the perimeter. -/
structure GridModel (R : RuralCompass α β ι) (t : ℤ) where
  X : Index t → Graph α β
  e : GridLink t → β
  subgraph : ∀ q, X q ≤ R.K
  connected : ∀ q, Connected (X q)
  disjoint : Pairwise fun q q' ↦ Disjoint (X q).vertexSet (X q').vertexSet
  avoids : ∀ q, Disjoint (X q).vertexSet R.H.C
  hasNode : ∀ q, ((X q).vertexSet ∩ R.nodes).Nonempty
  joins : ∀ l, Between R.K (e l) (X l.q) (X l.q')
  Y : Index t → Graph α (NodeEdge α ι)
  f : GridLink t → NodeEdge α ι
  nodeSubgraph : ∀ q, Y q ≤ R.nodeGraph
  /-- Each Y q is a tree. Independently, `nodeSubgraph` rules out loops in Y q
  because `R.nodeGraph` only joins distinct nodes. -/
  trees : ∀ q, IsTree (Y q)
  vertices : ∀ q, (Y q).vertexSet = (X q).vertexSet ∩ R.nodes
  nodeDisjoint : Pairwise fun q q' ↦ Disjoint (Y q).vertexSet (Y q').vertexSet
  nodeAvoids : ∀ q, Disjoint (Y q).vertexSet (R.H.C ∩ R.nodes)
  nodeJoins : ∀ l, Between R.nodeGraph (f l) (Y l.q) (Y l.q')

/-- Appendix D.8. A square with lower coordinates i,j and side s. Use integers
so that expansion and contraction have the same formula, even off the grid. -/
structure Square where
  i : ℤ
  j : ℤ
  s : ℤ

/-- Appendix D.8. The lattice points of S, including its boundary. -/
def Square.points (S : Square) : Set (ℤ × ℤ) :=
  Set.Icc (S.i, S.j) (S.i + S.s, S.j + S.s)

/-- Appendix D.8. S is a square in the t by t model if it has side at least two
and is contained in [2,t−1]². -/
def Square.Valid (S : Square) (t : ℤ) : Prop :=
  2 ≤ S.s ∧ S.points ⊆ Set.Icc (2, 2) (t - 1, t - 1)

/-- Appendix D.8. S⁺ʳ moves each side outwards by r. In particular S⁻¹ is S°. -/
def Square.expand (S : Square) (r : ℤ) : Square := ⟨S.i - r, S.j - r, S.s + 2 * r⟩

/-- Appendix D.8. Boundary indices of S. -/
def Square.boundary (S : Square) := S.points \ (S.expand (-1)).points

variable {R : RuralCompass α β ι} {t : ℤ}

namespace GridModel

variable (M : GridModel R t)

/-- Appendix D.8. A joining edge along the boundary with end x in the tree at q. -/
def BoundaryEnd (S : Square) (q : Index t) (l : GridLink t) (x : α) : Prop :=
  l.q.val ∈ S.boundary ∧ l.q'.val ∈ S.boundary ∧ (q = l.q ∨ q = l.q') ∧
    x ∈ (M.Y q).vertexSet ∧ R.nodeGraph.Inc (M.f l) x

/-- Appendix D.8. Trace Q(S) using the boundary links and the unique paths
in the boundary trees between the two incident links. -/
def cycleEdges (S : Square) : Set (NodeEdge α ι) :=
  {e | (∃ l, l.q.val ∈ S.boundary ∧ l.q'.val ∈ S.boundary ∧ e = M.f l) ∨
    ∃ q l l', l ≠ l' ∧ ∃ P : GraphPath (M.Y q),
      M.BoundaryEnd S q l P.first ∧ M.BoundaryEnd S q l' P.last ∧ e ∈ Set.range P.edge}

/-- Appendix D.8. The cycle Q(S) consists of the traced edges and their ends. -/
def Q (S : Square) : Graph α (NodeEdge α ι) :=
  (R.nodeGraph.restrict (M.cycleEdges S)).induce
    {x | ∃ e ∈ M.cycleEdges S, R.nodeGraph.Inc e x}

/-- Appendix D.8. Draw the trees at the selected indices and all model edges
between them. The choices S° and [t]² ∖ S give In(S) and Out(S), respectively. -/
def region (D : Drawing R.nodeGraph) (U : Set (ℤ × ℤ)) : Set Sphere :=
  (⋃ q : Index t, ⋃ _ : q.val ∈ U, D.image (M.Y q)) ∪
    ⋃ l : GridLink t, ⋃ _ : l.q.val ∈ U, ⋃ _ : l.q'.val ∈ U, D.edge (M.f l)

/-- Lemma D.23(1) (Square cycles). The closure of the side of Q(S) containing In(S). Take the
union of the components meeting In(S) so the definition needs no choice of a point. -/
def disk (D : Drawing R.nodeGraph) (S : Square) : Set Sphere :=
  closure (⋃ z ∈ M.region D (S.expand (-1)).points, connectedComponentIn (D.image (M.Q S))ᶜ z)

end GridModel

/-- Lemma D.23(1) (Square cycles). A closed disk on the sphere with the given boundary curve.
The homeomorphism carries the boundary to the unit circle. -/
def ClosedDisk (B Q : Set Sphere) : Prop :=
  frontier B = Q ∧ ∃ h : ↥B ≃ₜ ↥(Metric.closedBall (0 : ℂ) 1),
    ∀ x : B, x.val ∈ Q ↔ ‖(h x).val‖ = 1

/-- Lemma D.23 (Square cycles). Nodes whose drawings lie in a specified region of the sphere. -/
def nodesIn (D : Drawing R.nodeGraph) (B : Set Sphere) : Set α :=
  {x ∈ R.nodes | D.pos x ∈ B}

/-- Lemma D.24 (Separation in the compass). Test a node by its own position and a non-node by the
position of
some node of its flap. For a closed disk `B`, use `interior B` for inside and `Bᶜ`
for outside. Nodes on the boundary satisfy neither condition. -/
def compassVertices (D : Drawing R.nodeGraph) (B : Set Sphere) : Set α :=
  nodesIn D B ∪ {x ∈ R.K.vertexSet | x ∉ R.nodes ∧
    ∃ A, x ∈ (R.flap A).vertexSet ∧ ∃ u ∈ R.nd A, D.pos u ∈ B}

/-- Lemma D.25 (Width of grids). The binary cut space consists of the differences of free end
potentials. In characteristic two the difference is the sum. -/
def cut (a b : β → α) : BinarySpace β :=
  LinearMap.range (LinearMap.pi fun e ↦
    (LinearMap.proj (a e) : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2) + LinearMap.proj (b e))

/-- Lemma D.25 (Width of grids). First end of each grid edge. -/
abbrev start (k : ℕ) : GridEdge k → GridVertex k := (Disk.grid k).tail

/-- Lemma D.25 (Width of grids). Second end of each grid edge. -/
abbrev finish (k : ℕ) : GridEdge k → GridVertex k := (Disk.grid k).head

/-- Lemma D.25 (Width of grids). Connected branch sets for a grid minor of the graph with ends a,b.
Connectivity means a binary coloring constant across each internal edge is constant
on the whole set, equivalently there is no separation into two nonempty parts. -/
def HasGridMinor (a b : β → α) (k : ℕ) : Prop :=
  ∃ A : GridVertex k → Set α,
    (∀ i j x, x ∈ A i → x ∈ A j → i = j) ∧ (∀ i, (A i).Nonempty) ∧
    (∀ i, ∀ c : α → ZMod 2, (∀ e, a e ∈ A i → b e ∈ A i → c (a e) = c (b e)) →
      ∀ x ∈ A i, ∀ y ∈ A i, c x = c y) ∧
    (∀ e : GridEdge k, ∃ f, (a f ∈ A (start k e) ∧ b f ∈ A (finish k e)) ∨
      (a f ∈ A (finish k e) ∧ b f ∈ A (start k e)))

end GroupOptimization.DeltaModularIP.Deep
