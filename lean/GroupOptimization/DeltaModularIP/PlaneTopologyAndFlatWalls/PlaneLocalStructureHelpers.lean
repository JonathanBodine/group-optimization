import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.LabelState
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.WallGeometry

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function

namespace PlaneWall

variable {V E X : Type} {G : Graph V E}

/-- Lemma D.10(3). The unordered pair of faces of the half-disks is fixed
along the whole edge, allowing the two faces to coincide. -/
def EdgeSides [Fintype E] (G : Graph V E) (v : V → ℂ) (P : E → PolygonalPath)
    (faces : E → Set (Set Sphere)) : Prop :=
  ∀ e, ∀ p ∈ locus (P e).parts \ (P e).bends, ∀ r : ℝ, 0 < r →
    Radial (drawingParts P) p r →
    (∀ u, (∀ f b, G f b ≠ u) → r < Dist.dist p (v u)) →
    ∃ S T O U, (∃ u, directions (drawingParts P) p = {u,-u}) ∧
      sectors p r (directions (drawingParts P) p) = {S,T} ∧ S ≠ T ∧
      Face v P O ∧ Face v P U ∧ liftPlane S ⊆ O ∧ liftPlane T ⊆ U ∧ faces e = {O,U}

/-- Lemma D.10(4). One radius for each edge end, including both ends of loops.
At degree one the preceding and following sectors are the same sector. Sectors
of the complement omit any isolated vertices in the disk. -/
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

/-- Lemma D.13. Boundary arcs between successive marked points, in cyclic order.
The argument next wraps around from the last point to the first. -/
def BoundaryArcs {d : ℕ} (D : Set Sphere) (x : Fin d → ℂ) (α : Fin d → PolygonalPath)
    (next : Fin d → Fin d) : Prop :=
  Injective x ∧ (∀ j, (α j).Arc (x j) (x (next j))) ∧
  frontier D = ⋃ j, liftPlane (locus (α j).parts) ∧
  ∀ j k, j ≠ k → locus (α j).parts ∩ locus (α k).parts ⊆
    ({x j, x (next j)} ∩ {x k, x (next k)})

/-- Step 2. For even readings, Q admits an odd charge iff v₀ lies in `readsPart T P Q`. -/
def ChargeCase (H : Wall G) (T : BinarySpace E)
    (P : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) (v₀ : V) (S : Set Point) (α : ℕ) : Prop :=
  let oddSites := ⋃ Q ∈ {Q ∈ parts H T | v₀ ∈ readsPart T P Q}, active H T P Q ∅
  Disjoint S oddSites ∨ ∀ S' ⊆ S, Square H.h α S' → S'.Nonempty → (S' ∩ oddSites).Nonempty

/-- Step 3. The center of the coordinate box of the central wall, before
translating to the coordinates of H. -/
def center (h : ℕ) : ℝ × ℝ := (((2:ℝ)*h+1)/2, ((h:ℝ)+1)/2)

/-- Step 3. The t-box of a wall in its own coordinates. -/
def box (h : ℕ) (t : ℝ) : Set Point :=
  {u ∈ sites h | |(coord u).1 - (center h).1| ≤ t*(2*h-1 : ℝ)/2 ∧
    |(coord u).2 - (center h).2| ≤ t*(h-1 : ℝ)/2}

/-- Step 3. Element labels of the subedges leaving square vertices toward increasing
coordinates, together with all coordinates of parts active on the square. -/
def squareLabels (H : Wall G) (T : BinarySpace E)
    (P : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) (S : Set Point) :=
  (⋃ l ∈ {l ∈ links H.h | l.1 ∈ S}, H.path l) ∪
    ⋃₀ {Q ∈ parts H T | (active H T P Q ∅ ∩ S).Nonempty}

/-- Theorem 8.14, Steps 1–3. A term of the current subsequence, after refinement
and the sparse or dense choice. Vtx consists of all vertices of H. G is used
only on subedges, T is zero on them, and only the restriction of P to T matters.
The last two fields record the margins and locality established before (L). -/
structure Central (p b α : ℕ) where
  E : Type
  Vtx : Type
  [edgesFinite : Fintype E]
  [verticesFinite : Fintype Vtx]
  parameters : 5 ≤ p ∧ 1 ≤ b ∧ 1 ≤ α
  G : Graph Vtx E
  H : Wall G
  allVertices : H.vertices = Set.univ
  fewOmitted : H.omitted.ncard ≤ α
  connected : Linked G H.edges H.vertices
  V : BinarySpace E
  exclusion : NoClique V p ∧ NoClique (dual V) p
  T : BinarySpace E
  offWall : ∀ z ∈ T, support z ⊆ H.edgesᶜ
  P : (E → ZMod 2) →ₗ[ZMod 2] (Vtx → ZMod 2)
  even : ∀ z ∈ T, ∑ v, P z v = 0
  Att : BinarySpace E
  readings : ∀ x, x ∈ Att ↔ ∃ a, Set.EqOn x (gradient G a) H.edges ∧
    ∀ z ∈ T, x ⬝ᵥ z = a ⬝ᵥ P z
  close : dist V Att ≤ b
  n : ℕ
  S : Set Point
  square : Square H.h n S
  position : ∀ u ∈ S, ‖coord u - ((H.h : ℝ), (H.h : ℝ)/2)‖ ≤ (H.h : ℝ)/100
  avoids : ∀ l ∈ H.omitted, l.1 ∉ S ∧ l.2 ∉ S
  o : Point
  nearCorner : o ∈ sites H.h ∧ ∃ j, ‖coord o - coord (corners H.h j)‖ ≤ (α : ℝ)
  diameter : ∀ Q ∈ parts H T, (active H T P Q ∅ ∩ S).Nonempty →
    ∀ u ∈ active H T P Q {H.vertex o}, ∀ v ∈ active H T P Q {H.vertex o},
      ‖coord u - coord v‖ ≤ (α : ℝ)
  regular : Regular (proj Att (squareLabels H T P S))
  dichotomy : ChargeCase H T P (H.vertex o) S α
  Hc : Wall G
  d : Point
  subwall : Subwall Hc H d
  size : Hc.h = n / 4
  margin : ∀ u ∈ Set.Icc (1,1) (2*Hc.h,Hc.h), d + u ∈ S ∧
    ∀ v ∈ sites H.h \ S, (n : ℝ)/8 ≤ ‖coord (d + u) - coord v‖
  groundOutside : H.vertex o ∉ Hc.vertices
  retainedReads : ∀ Q ∈ parts H T, ∀ u ∈ box Hc.h (1/2), d + u ∈ active H T P Q ∅ →
    readsPart T P Q \ {H.vertex o} ⊆ Hc.vertices

attribute [scoped instance] Central.edgesFinite Central.verticesFinite

variable {p b α : ℕ} (A : Central p b α)

/-- Step 3. Retained parts are active on the half-box. -/
def Central.retained : Set (Set A.E) :=
  {Q ∈ parts A.H A.T | ∃ u ∈ box A.Hc.h (1/2), A.d + u ∈ active A.H A.T A.P Q ∅}

/-- Step 3. The retained nonwall coordinates F_R. -/
def Central.FR := ⋃₀ A.retained

/-- Step 3. The central ground set E_R. -/
def Central.R := A.Hc.edges ∪ A.FR

/-- Step 3. The central space V̌ is a projection of the input with attached readings. -/
def Central.checkV := proj A.Att A.R

/-- Step 3. T_R, written with zero extension to the original ground set. -/
def Central.TR := {z ∈ A.T | support z ⊆ A.FR}

/-- Step 1. Grounding removes only v₀ from `readsPart`, keeping subdivision vertices it owns. -/
def Central.charge (z : A.E → ZMod 2) := ({A.H.vertex A.o}ᶜ : Set A.Vtx).indicator (A.P z)

/-- Step 3. Use coordinates local to Hc for all locations. -/
def Central.loc (e : A.R) : Set Point :=
  A.Hc.location e.val ∪
    {u ∈ sites A.Hc.h | ∃ Q ∈ A.retained, e.val ∈ Q ∧
      A.d + u ∈ active A.H A.T A.P Q {A.H.vertex A.o}}

/-- Claim 1. Read a vector on E_R as a vector on E extended by zero. -/
def Central.extend (x : A.R → ZMod 2) (e : A.E) : ZMod 2 :=
  if he : e ∈ A.R then x ⟨e,he⟩ else 0

/-- Step 4. Fringe subedges have locations outside the third-box. -/
def Central.fringe : Set A.R :=
  {e | e.val ∈ A.Hc.edges ∧ Disjoint (A.loc e) (box A.Hc.h (1/3))}

/-- Step 5. Disks and annuli in the maximum norm. The absence of an inner
radius denotes a disk. -/
structure Region where
  c : ℝ × ℝ
  inner : Option ℝ
  outer : ℝ

/-- Step 5. The set B(c,r) of wall vertices in a closed square disk. -/
def ballSites (h : ℕ) (c : ℝ × ℝ) (r : ℝ) :=
  {u ∈ sites h | ‖coord u - c‖ ≤ r}

/-- Step 5. Take the outer disk and remove the closed inner disk if present. -/
def Region.points (U : Region) (h : ℕ) :=
  ballSites h U.c U.outer \ U.inner.elim ∅ (ballSites h U.c)

/-- Step 5. The middle third in radius for an annulus, the central third for a disk. -/
def Region.middle (U : Region) : Region :=
  match U.inner with
  | none => ⟨U.c, none, U.outer/3⟩
  | some r => ⟨U.c, some (r + (U.outer-r)/3), r + 2*(U.outer-r)/3⟩

/-- Step 5. The entire enlarged square must lie in the central third-box. -/
def Admissible (U : Region) : Prop :=
  (match U.inner with
   | none => 3 * scale α ≤ U.outer
   | some r => scale α ≤ r ∧ 3 * scale α ≤ U.outer - r) ∧
  ∀ x : ℝ × ℝ, ‖x - U.c‖ ≤ U.outer + scale α →
    |x.1 - (center A.Hc.h).1| ≤ (1/3)*(2*A.Hc.h-1 : ℝ)/2 ∧
    |x.2 - (center A.Hc.h).2| ≤ (1/3)*(A.Hc.h-1 : ℝ)/2

/-- Step 5. Elements of E_R meeting a region. -/
def touching (U : Region) : Set A.R :=
  {e | (A.loc e ∩ U.points A.Hc.h).Nonempty}

/-- Step 5. Elements inside an annulus, up to and including the inner radius. -/
def inside (U : Region) : Set A.R :=
  {e | ∃ r, U.inner = some r ∧ A.loc e ⊆ ballSites A.Hc.h U.c r}

/-- Step 5. Elements outside an annulus, strictly beyond the outer radius. -/
def outside (U : Region) : Set A.R :=
  {e | Disjoint (A.loc e) (ballSites A.Hc.h U.c U.outer)}

/-- Claim 3. An actual component of a projection, in the original coordinates. -/
def ProjectionComponent {I : Type} (U : BinarySpace I) (D C : Set I) : Prop :=
  C ⊆ D ∧ Component (proj U D) (Subtype.val ⁻¹' C)

/-! ## Theorem 8.14, Steps 6–11. Pieces and their supports -/

/-- Step 6. The elementary vectors of the orthogonal complement of the direct
sum of the sections on the groups groups. -/
def tests {I : Type} [Fintype I] (U : BinarySpace I) (groups : Set (Set I)) :=
  {t | Elementary (dual (⨆ S ∈ groups, U ⊓ LinearMap.ker (read (ZMod 2)
    (Subtype.val : ↥(Sᶜ) → I)))) t}

/-- Step 6. The graph supplied by the graphic structure theorem, before
deleting loops and redundant readings. -/
def GraphicTests {I : Type} [Fintype I] (U : BinarySpace I) (groups : Set (Set I)) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : Graph V ↥(tests U groups)),
    ∀ y, y ∈ cut G ↔ ∃ x ∈ U, ∀ t, y t = x ⬝ᵥ t.val

/-- Step 7. The pieces are the components of the sections on groups and
the singletons outside all groups. -/
def PiecesOf {I : Type} (U : BinarySpace I) (groups : Set (Set I)) : Set (Set I) :=
  {Y | (∃ S ∈ groups, Y ⊆ S ∧ Component (sect U S) (Subtype.val ⁻¹' Y)) ∨
    ∃ e ∉ ⋃₀ groups, Y = {e}}

/-- Step 7. The quotient of a piece's projection by its section. -/
abbrev PieceClasses {I : Type} (U : BinarySpace I) (Y : Set I) :=
  Classes (proj U Y) (sect U Y)

/-- Step 7. Each device pairs ζ with the representatives of π(ζ). -/
def PieceDevice {I : Type} (U : BinarySpace I) (Y : Set I) (D : Device Y)
    (π : (Fin 2 → ZMod 2) →ₗ[ZMod 2] PieceClasses U Y) : Prop :=
  Surjective π ∧ ∀ ζ x, (ζ,x) ∈ D.rel ↔
    ∃ hx : x ∈ proj U Y, coset (proj U Y) (sect U Y) ⟨x,hx⟩ = π ζ

/-- Step 7. The exposed reading χ(x). Evaluating j = f ∘ π on any lift ζ
of the class of x on the piece gives f of that class. -/
def Exposes {I J : Type} (U : BinarySpace I) (D : Compression I J)
    (π : ∀ i, (Fin 2 → ZMod 2) →ₗ[ZMod 2] PieceClasses U (deviceSet D i))
    (x : I → ZMod 2) (y : J → ZMod 2) : Prop :=
  (∀ e, y (D.coord (.inl e)) = x e.val) ∧
  ∀ i, let Y := deviceSet D i
       ∃ (hx : (fun e : Y ↦ x e.val) ∈ proj U Y) (ζ : Fin 2 → ZMod 2),
         coset (proj U Y) (sect U Y) ⟨_,hx⟩ = π i ζ ∧
         ∀ j : (D.device i).marks, y (D.coord (.inr ⟨i,j⟩)) = j.val ζ

/-- Steps 6–7. Polarity, small groups and the compression data. The equality
with the image of χ defines V̄₀ independently of the expansion assertion in Claim 4. -/
structure Pieces where
  U : BinarySpace A.R
  polarity : U = A.checkV ∨ U = dual A.checkV
  connected : ConnectedSpace U
  large : 130 < A.Hc.h - 1 ∧ 3 * 130^2 < (A.Hc.h - 1)^2
  groups : Set (Set A.R)
  separate : groups.PairwiseDisjoint id
  small : ∀ S ∈ groups, conn A.checkV S ≤ 2 ∧ A.Hc.Small 10 (Subtype.val '' S)
  graphic : GraphicTests U groups
  J : Type
  [finiteJ : Fintype J]
  D : Compression A.R J
  devices : Set.BijOn (deviceSet D) Set.univ {Y ∈ PiecesOf U groups | Y ⊆ ⋃₀ groups}
  free : ∀ e, D.tag e = none ↔ e ∉ ⋃₀ groups
  π : ∀ i, (Fin 2 → ZMod 2) →ₗ[ZMod 2] PieceClasses U (deviceSet D i)
  relation : ∀ i, PieceDevice U (deviceSet D i) (D.device i) (π i)
  bar : BinarySpace J
  image : ∀ y, y ∈ bar ↔ ∃ x ∈ U, Exposes U D π x y

attribute [scoped instance] Pieces.finiteJ

variable {A} (P : Pieces A)

/-- Step 7. The partition 𝒴 of the central ground set. -/
def Pieces.family := PiecesOf P.U P.groups

/-- Step 7. The piece to which a coordinate of J belongs. -/
def Pieces.piece (j : P.J) : Set A.R :=
  match P.D.coord.symm j with
  | .inl e => {e.val}
  | .inr m => deviceSet P.D m.fst

/-- Step 7. The exposed elements J(𝒴₀). -/
def Pieces.exposed (Y : Set (Set A.R)) : Set P.J := P.piece ⁻¹' Y

/-- Claim 5. The additive rank correction ω. -/
def Pieces.correction (Y : Set (Set A.R)) :=
  ∑ S ∈ Y.toFinset, finrank (ZMod 2) (sect P.U S)

/-- Step 9. The diameter bound θ, with c_w = 6·130² and m_b = c_w + 3. -/
def theta (α : ℕ) : ℝ := 36 * (6 * 130^2 + 3 + 1) * scale α

/-- Step 9. All wall vertices at which a piece is located. -/
def Central.locations (A : Central p b α) (Y : Set A.R) := ⋃ e ∈ Y, A.loc e

/-- Step 10. The disk B. -/
def diskB (h : ℕ) : Region := ⟨center h, none, ↑(h / 100)⟩

/-- Step 10. Band number k, counted from one. -/
def band (h α k : ℕ) : Region :=
  let gap := 2 * theta α + 9 * scale α
  let τ := 3 * (theta α + 3 * scale α)
  let r := (diskB h).outer + k * gap
  ⟨center h, some (r + (k-1 : ℕ) * τ), r + k * τ⟩

/-- Step 10. One more band than there are pairs among ν₀ vertices. -/
def bands (h α p' : ℕ) : Set Region :=
  band h α '' Set.Icc 1 (Nat.choose (Nat.choose p' 2) 2 + 1)

/-- Step 10. E' is the union of the pieces meeting the region. -/
def Pieces.regionLabels (U : Region) :=
  ⋃₀ {Y ∈ P.family | (Y ∩ touching A U).Nonempty}

/-- Step 10. The pieces meeting the central component, which contains all
elements touching the middle. -/
def Pieces.regionPieces (U : Region) :=
  {Y ∈ P.family | ∃ C, ProjectionComponent P.U (P.regionLabels U) C ∧
    touching A U.middle ⊆ C ∧ (Y ∩ C).Nonempty}

/-- Step 10. Edges of the support Γ_U. -/
def Pieces.supportEdges (U : Region) := P.exposed (P.regionPieces U)

/-- Steps 8–10. The loopless graph Γ₀ of Claim 4, the clique exclusion
of Step 8 and the disk and bands chosen in Step 10. -/
structure Supports (p' : ℕ) where
  W : Type
  [finiteW : Fintype W]
  Γ : Graph W P.J
  loopless : ∀ j, Γ j false ≠ Γ j true
  represents : P.bar = cut Γ
  exclusion : NoClique P.bar p'
  fit : ∀ U ∈ insert (diskB A.Hc.h) (bands A.Hc.h α p'),
    U.points A.Hc.h ⊆ box A.Hc.h (1/4) ∧ Admissible A U

attribute [scoped instance] Supports.finiteW

/-- Claim 7. The support is connected and deleting any one vertex
leaves every two remaining vertices connected. -/
def NoCut (G : Graph V E) (S : Set E) : Prop :=
  Linked G S (ends G S) ∧
  ∀ v ∈ ends G S, ∀ x ∈ ends G S \ {v}, ∀ y ∈ ends G S \ {v},
    Joined G S (ends G S \ {v}) x y

/-- Claim 7. The cut space of the subgraph on an edge set and its ends.
Isolated vertices can have arbitrary potentials. -/
def cutOn (G : Graph V E) (S : Set E) := cut (fun e : S ↦ G e.val)

/-- Claim 8. The branch-width of the support of B in the current term. -/
def Pieces.diskWidth := branchWidth (proj P.bar (P.supportEdges (diskB A.Hc.h)))

/-- Step 12. Inner pieces exclude the pieces of the band itself. -/
def Pieces.inner (U : Region) :=
  {Y ∈ P.family \ P.regionPieces U | Y ⊆ inside A U.middle}

/-- Step 12. Outer pieces exclude the pieces of the band itself. -/
def Pieces.outer (U : Region) :=
  {Y ∈ P.family \ P.regionPieces U | Y ⊆ outside A U.middle}

variable {P} {p' : ℕ} (S : Supports P p')

/-- Step 12. Four flat dividing subwalls of the same even height, chosen
inside the support of the disk. Γˣ keeps the edges of H' through deleted vertices. -/
structure FlatWalls where
  H' : Wall S.Γ
  full : H'.omitted = ∅
  height : Even (H'.h - 1) ∧ p'^2+2 ≤ H'.h - 1
  disk : H'.edges ⊆ P.supportEdges (diskB A.Hc.h)
  X : Set S.W
  small : X.ncard < Nat.choose p' 2
  h : ℕ
  even : 2 ≤ h ∧ Even h
  H : Fin 4 → Wall S.Γ
  sub : ∀ j, (H j).h = h+1 ∧ ∃ d, Subwall (H j) H' d
  disjoint : Pairwise (fun i j ↦ Disjoint (H i).vertices (H j).vertices)
  avoids : ∀ j, Disjoint (H j).vertices X
  flat : ∀ j, (H j).Flat (induced S.Γ Set.univ Xᶜ ∪ H'.edges)
  dividing : ∀ j, Dividing (H j) H' (induced S.Γ Set.univ Xᶜ ∪ H'.edges)
  bandA : Region
  chosen : bandA ∈ bands A.Hc.h α p'
  few : (ends S.Γ (P.supportEdges bandA) ∩ X).ncard ≤ 1

variable {S} (F : FlatWalls S)

/-- Step 12. Edges of Γ₀ after deleting X. -/
def FlatWalls.remaining := induced S.Γ Set.univ F.Xᶜ

/-- Step 12. Vertex set of the band support after deleting X. -/
def FlatWalls.bandVertices := ends S.Γ (P.supportEdges F.bandA) \ F.X

/-- Step 12. Vertex set of Kⱼ⁺ in Γˣ. -/
def FlatWalls.plus (j : Fin 4) := (F.H j).compass (F.remaining ∪ F.H'.edges)

/-- Step 12. V_in consists of vertices off the band incident with inner edges. -/
def FlatWalls.Vin :=
  ends S.Γ (P.exposed (P.inner F.bandA)) \ ends S.Γ (P.supportEdges F.bandA)

end PlaneWall
open PlaneWall

/-! ## Statements in paper order -/

section

variable {C : PolygonalPath}

theorem Disk.DrawingFacts.piece {i : ℕ} (hi : i < C.n) :
    linePart (C.step i) ⊆ locus C.parts :=
  Set.subset_biUnion_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)

theorem Disk.DrawingFacts.atEnd {c : Prop} (h : C.Simple c)
    {i : ℕ} (hi : i < C.n) {z : ℂ} (hz : z ∈ linePart (C.step i))
    (hb : z ∈ C.bends) (cl : c → C.w C.n = C.w 0) :
    z = C.w i ∨ z = C.w (i+1) := by
  obtain ⟨j,hj,rfl⟩ := hb
  change j ≤ C.n at hj
  by_cases eq : j = i
  · exact .inl (congrArg C.w eq)
  by_cases eq' : j = i+1
  · exact .inr (congrArg C.w eq')
  rcases lt_or_gt_of_ne eq with lt | gt
  · rcases h.2 j i lt hi ⟨left_mem_segment ℝ _ _, hz⟩ with ⟨_,a⟩ | ⟨hc,_,last,a⟩
    · exact .inl a
    · exact .inr (a.trans ((cl hc).symm.trans (congrArg C.w last.symm)))
  · have hz' : C.w j ∈ linePart (C.step (j-1)) := by
      simpa [linePart, PolygonalPath.step, Nat.sub_add_cancel (show 1 ≤ j by omega)] using
        right_mem_segment ℝ (C.w (j-1)) (C.w j)
    rcases h.2 i (j-1) (by omega) (by omega) ⟨hz,hz'⟩ with ⟨eqj,a⟩ | ⟨_,first,_,a⟩
    · exact .inr (a.trans (congrArg C.w eqj))
    · exact .inl (a.trans (congrArg C.w first.symm))

theorem Disk.DrawingFacts.common {c : Prop} (h : C.Simple c)
    (size : c → 3 ≤ C.n) (cl : c → C.w C.n = C.w 0) : CommonEnds C.parts := by
  have ord {i j} (lt : i < j) (hj : j < C.n)
      (meet : (linePart (C.step i) ∩ linePart (C.step j)).Nonempty) :
      ∃ z ∈ ({(C.step i).1,(C.step i).2} ∩ {(C.step j).1,(C.step j).2} : Set ℂ),
        linePart (C.step i) ∩ linePart (C.step j) ⊆ {z} := by
    by_cases adj : j = i+1
    · refine ⟨C.w j, ⟨.inr (congrArg C.w adj), .inl rfl⟩, ?_⟩
      intro z hz
      rcases h.2 i j lt hj hz with ⟨_,a⟩ | ⟨hc,b,d,_⟩
      · exact a
      · have := size hc
        omega
    by_cases wrap : c ∧ i = 0 ∧ j+1 = C.n
    · refine ⟨C.w 0, ⟨.inl (congrArg C.w wrap.2.1.symm),
        .inr ((cl wrap.1).symm.trans (congrArg C.w wrap.2.2.symm))⟩, ?_⟩
      intro z hz
      exact (h.2 i j lt hj hz).elim (fun a ↦ (adj a.1).elim) fun a ↦ a.2.2.2
    · obtain ⟨z,hz⟩ := meet
      exact (h.2 i j lt hj hz).elim (fun a ↦ (adj a.1).elim)
        (fun a ↦ (wrap ⟨a.1,a.2.1,a.2.2.1⟩).elim)
  intro s hs t ht ne
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
  by_cases dis : Disjoint (linePart (C.step i)) (linePart (C.step j))
  · exact .inl dis
  right
  have meet := Set.not_disjoint_iff_nonempty_inter.mp dis
  rcases lt_or_gt_of_ne (ne ∘ congrArg C.step) with lt | gt
  · obtain ⟨z,hz,sub⟩ := ord lt (Finset.mem_range.mp hj) meet
    obtain ⟨x,hx⟩ := meet
    exact ⟨z,hz,Set.Subset.antisymm sub (Set.singleton_subset_iff.mpr ((show x = z from sub hx) ▸ hx))⟩
  · rw [Set.inter_comm] at meet
    obtain ⟨z,hz,sub⟩ := ord gt (Finset.mem_range.mp hi) meet
    refine ⟨z,⟨hz.2,hz.1⟩, ?_⟩
    rw [Set.inter_comm]
    obtain ⟨x,hx⟩ := meet
    exact Set.Subset.antisymm sub (Set.singleton_subset_iff.mpr ((show x = z from sub hx) ▸ hx))

theorem Disk.DrawingFacts.unique {X : Set ℂ} {O U : Set Sphere}
    (ho : Side X O) (hu : Side X U) {z : Sphere} (zo : z ∈ O) (zu : z ∈ U) : O = U := by
  obtain ⟨_,_,rfl⟩ := ho
  obtain ⟨_,_,rfl⟩ := hu
  exact (connectedComponentIn_eq zo).trans (connectedComponentIn_eq zu).symm

theorem Disk.DrawingFacts.nonzero {c : Prop} (h : C.Simple c) :
    ∀ s ∈ C.parts, s.1 ≠ s.2 := by
  intro s hs
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
  exact h.1 i (Finset.mem_range.mp hi)

theorem planeLocalStructure_aux_chain {c : Prop} (h : C.Simple c) (hn : 1 ≤ C.n)
    (cl : c → C.w C.n = C.w 0) :
    ∃ f : ℝ → Sphere, ContinuousOn f (Set.Icc 0 C.n) ∧
      f '' Set.Icc 0 C.n = liftPlane (locus C.parts) ∧
      f 0 = ↑(C.w 0) ∧ f C.n = ↑(C.w C.n) ∧
      Set.InjOn f (Set.Ico 0 C.n) ∧ (¬ c → Set.InjOn f (Set.Icc 0 C.n)) := by
  let D (i : Fin C.n) := Set.Icc (i.val : ℝ) (i.val+1)
  let g (i : Fin C.n) (t : ℝ) : Sphere :=
    ↑(AffineMap.lineMap (C.w i) (C.w (i.val+1)) (t-i.val))
  have gi (i) : Injective (g i) := fun _ _ he ↦ sub_left_inj.mp
    (AffineMap.lineMap_injective ℝ (h.1 i i.isLt) (OnePoint.coe_injective he))
  have start (i) : g i i.val = ↑(C.w i) := by simp [g]
  have stop (i) : g i (i.val+1) = ↑(C.w (i.val+1)) := by simp [g]
  have mem (i t) (ht : t ∈ D i) : g i t ∈ liftPlane (linePart (C.step i)) := by
    rw [linePart,segment_eq_image_lineMap]
    exact ⟨_,⟨_,⟨sub_nonneg.mpr ht.1,sub_le_iff_le_add'.mpr ht.2⟩,rfl⟩,rfl⟩
  have agree (i j) (t : ℝ) (hi : t ∈ D i) (hj : t ∈ D j) (lt : i < j) :
      g i t = g j t := by
    have hl : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    have eq : (i.val : ℝ) + 1 = j.val := le_antisymm hl (hj.1.trans hi.2)
    have he : i.val+1 = j.val := by exact_mod_cast eq
    have ht : t = i.val+1 := le_antisymm hi.2 (hl.trans hj.1)
    rw [ht,stop,eq,start,he]
  let f := fun t : ℝ ↦ if he : ∃ i, t ∈ D i then g he.choose t else ↑(C.w 0)
  have eq (i t) (hi : t ∈ D i) : f t = g i t := by
    have ex : ∃ j, t ∈ D j := ⟨i,hi⟩
    simp only [f,dite_eq_left ex]
    rcases lt_trichotomy ex.choose i with ht|ht|ht
    · exact agree _ _ _ ex.choose_spec hi ht
    · rw [ht]
    exact (agree _ _ _ hi ex.choose_spec ht).symm
  let last : Fin C.n := ⟨C.n-1,by omega⟩
  have lastEq : last.val+1 = C.n := Nat.sub_add_cancel hn
  have lastReal : (last.val : ℝ) + 1 = C.n := by exact_mod_cast lastEq
  have cover (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) C.n) : ∃ i, t ∈ D i := by
    rcases ht.2.eq_or_lt with rfl|lt
    · exact ⟨last,by unfold D; rw [← lastReal]; simp⟩
    have hi : ⌊t⌋₊ < C.n := (Nat.floor_lt ht.1).mpr lt
    exact ⟨⟨_,hi⟩,Nat.floor_le ht.1,(Nat.lt_floor_add_one t).le⟩
  have union : Set.Icc (0:ℝ) C.n = ⋃ i, D i := by
    ext t
    rw [Set.mem_iUnion]
    refine ⟨cover t,?_⟩
    rintro ⟨i,a,b⟩
    exact ⟨(Nat.cast_nonneg _).trans a,b.trans (by exact_mod_cast (show i.val+1 ≤ C.n from i.isLt))⟩
  have ordered (i j : Fin C.n) (lt : i < j) (t s) (hi : t ∈ D i) (hj : s ∈ D j)
      (he : f t = f s) : t = s ∨ (c ∧ s = C.n) := by
    rw [eq i _ hi,eq j _ hj] at he
    obtain ⟨z,hz,h₁⟩ := mem i _ hi
    obtain ⟨w,hw,h₂⟩ := mem j _ hj
    obtain rfl := OnePoint.coe_injective (h₁.trans (he.trans h₂.symm))
    rcases h.2 i j lt j.isLt ⟨hz,hw⟩ with ⟨adj,rfl⟩|⟨hc,_,tail,rfl⟩
    · have ht := gi i (h₁.symm.trans (by rw [stop,adj]))
      have hs := gi j (h₂.symm.trans (start j).symm)
      exact .inl (by rw [ht,hs,adj,Nat.cast_add,Nat.cast_one])
    have hs := gi j (h₂.symm.trans (by rw [stop,tail,cl hc]))
    exact .inr ⟨hc,by rw [hs,← Nat.cast_one (R := ℝ),← Nat.cast_add,tail]⟩
  have inj {t s} (ht : t ∈ Set.Icc (0:ℝ) C.n) (hs : s ∈ Set.Icc (0:ℝ) C.n)
      (he : f t = f s) (no : c → t ≠ C.n ∧ s ≠ C.n) : t = s := by
    obtain ⟨i,hi⟩ := cover _ ht
    obtain ⟨j,hj⟩ := cover _ hs
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (ordered _ _ lt _ _ hi hj he).resolve_right fun h ↦ (no h.1).2 h.2
    · exact gi i ((eq i _ hi).symm.trans (he.trans (eq i _ hj)))
    exact ((ordered _ _ gt _ _ hj hi he.symm).resolve_right fun h ↦ (no h.1).1 h.2).symm
  refine ⟨f,?_,?_,?_,?_,fun _ ht _ hs he ↦ inj (Set.Ico_subset_Icc_self ht)
    (Set.Ico_subset_Icc_self hs) he (fun _ ↦ ⟨ht.2.ne,hs.2.ne⟩),
    fun nc _ ht _ hs he ↦ inj ht hs he (fun a ↦ (nc a).elim)⟩
  · rw [union]
    apply (locallyFinite_of_finite D).continuousOn_iUnion (fun _ ↦ isClosed_Icc)
    intro i
    have cg : Continuous (g i) := OnePoint.continuous_coe.comp (by
      simp only [AffineMap.lineMap_apply]; fun_prop)
    exact cg.continuousOn.congr (eq i)
  · rw [union,Set.image_iUnion]
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨i,t,ht,rfl⟩ := Set.mem_iUnion.mp hy
      rw [eq i t ht]
      exact Set.image_mono (Disk.DrawingFacts.piece i.isLt) (mem i t ht)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,hs,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
    let i : Fin C.n := ⟨k,Finset.mem_range.mp hk⟩
    rw [linePart,segment_eq_image_lineMap] at hx
    obtain ⟨s,hs,rfl⟩ := hx
    have hd : s + i.val ∈ D i := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    exact Set.mem_iUnion.mpr ⟨i,_,hd,by rw [eq i _ hd]; simp only [g,add_sub_cancel_right]; rfl⟩
  · let i : Fin C.n := ⟨0,hn⟩
    simpa [i] using (eq i _ (Set.left_mem_Icc.mpr (by linarith : (i.val:ℝ) ≤ i.val+1))).trans (start i)
  rw [← lastReal,eq last _ (Set.right_mem_Icc.mpr (by linarith)),stop,lastEq]

theorem planeLocalStructure_aux_curve (h : C.Curve) :
    Disk.Curve (liftPlane (locus C.parts)) := by
  obtain ⟨f,hc,eq,first,last,inj,_⟩ := planeLocalStructure_aux_chain h.2.2 (by have := h.1; omega)
    (fun _ ↦ h.2.1)
  let p : ℝ := C.n
  have pos : 0 < p := by unfold p; exact_mod_cast (show 0 < C.n by have := h.1; omega)
  let _ : Fact (0 < p) := ⟨pos⟩
  have close : f 0 = f (0+p) := by rw [zero_add,first,show p = C.n from rfl,last,h.2.1]
  let g := AddCircle.liftIco p 0 f
  have gi : Injective g := by
    intro x y he
    apply (AddCircle.equivIco p 0).injective
    apply Subtype.ext
    have mem (a : AddCircle p) : (AddCircle.equivIco p 0 a).val ∈ Set.Ico 0 p := by
      simpa using (AddCircle.equivIco p 0 a).property
    exact inj (mem x) (mem y) he
  have cg : Continuous g := AddCircle.liftIco_continuous close (by rw [zero_add]; exact hc)
  have hg : Set.range g = liftPlane (locus C.parts) := by
    rw [← eq]
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,Set.Ico_subset_Icc_self (show (AddCircle.equivIco p 0 x).val ∈ Set.Ico 0 p by
        simpa using (AddCircle.equivIco p 0 x).property),rfl⟩
    rintro ⟨t,ht,rfl⟩
    have lift (s : ℝ) (hs : s ∈ Set.Ico 0 p) : f s ∈ Set.range g :=
      ⟨s,AddCircle.liftIco_coe_apply (by simpa using hs)⟩
    rcases ht.2.eq_or_lt with e|lt
    · rw [zero_add] at close
      rw [e,← show f 0 = f C.n from close]
      exact lift 0 ⟨le_rfl,pos⟩
    exact lift t ⟨ht.1,lt⟩
  let e := Equiv.ofInjective g gi
  have he : Continuous e := cg.subtype_mk _
  exact ⟨((Homeomorph.setCongr hg.symm).trans he.homeoOfEquivCompactToT2.symm).trans
    (AddCircle.homeomorphCircle pos.ne')⟩

open Real

variable {p x y z : ℂ} {r : ℝ} {Ξ : PolygonalSet}

theorem Disk.DrawingFacts.ray_add (a b : ℝ) : ray (a+b) = ray a * ray b := by
  simp [ray, add_mul, Complex.exp_add]

theorem Disk.DrawingFacts.ray_ne {a b : ℝ} (lt : a < b) (bd : b < a + 2*π) :
    ray a ≠ ray b := by
  intro eq
  exact lt.ne (Circle.exp_injOn_Icc (show b-a < 2*π by linarith)
    (Set.left_mem_Icc.mpr lt.le) (Set.right_mem_Icc.mpr lt.le) (Subtype.ext eq))

theorem Disk.DrawingFacts.half (a : ℝ) :
    Consecutive {ray a,-ray a} a (a+π) := by
  have opp : ray (a+π) = -ray a := by
    rw [Disk.DrawingFacts.ray_add, show ray π = -1 from Complex.exp_pi_mul_I, mul_neg_one]
  refine ⟨by linarith [pi_pos], by linarith [pi_pos], .inl rfl, .inr opp, ?_⟩
  rintro t ⟨lo,hi⟩ (eq | eq)
  · exact Disk.DrawingFacts.ray_ne lo (by linarith [pi_pos]) eq.symm
  · exact Disk.DrawingFacts.ray_ne hi (by linarith [pi_pos]) (eq.trans opp.symm)

theorem Disk.DrawingFacts.angles {R : Set ℂ} (fin : R.Finite)
    {t : ℝ} (ht : ray t ∈ R) : ∃ a b, Consecutive R a t ∧ Consecutive R t b := by
  let A := {u ∈ Set.Ico (t - 2*π) t | ray u ∈ R}
  let B := {u ∈ Set.Ioc t (t + 2*π) | ray u ∈ R}
  have fA : A.Finite := Set.Finite.of_injOn (f := ray) (fun _ h ↦ h.2)
    (fun _ x _ y eq ↦ Circle.exp_injOn_Ico (by linarith : t - (t - 2*π) ≤ 2*π)
      x.1 y.1 (Subtype.ext eq)) fin
  have fB : B.Finite := Set.Finite.of_injOn (f := ray) (fun _ h ↦ h.2)
    (fun _ x _ y eq ↦ Circle.exp_injOn_Ioc (by linarith : t + 2*π - t ≤ 2*π)
      x.1 y.1 (Subtype.ext eq)) fin
  have neg : ray (t-2*π) = ray t := congrArg Subtype.val (Circle.exp_sub_two_pi t)
  have pos : ray (t+2*π) = ray t := congrArg Subtype.val (Circle.exp_add_two_pi t)
  obtain ⟨a,⟨⟨ha,h⟩,ra⟩,ma⟩ := Set.exists_max_image A id fA
    ⟨_,⟨le_rfl,by linarith [pi_pos]⟩,neg.symm ▸ ht⟩
  obtain ⟨b,⟨⟨k,hb⟩,rb⟩,mb⟩ := Set.exists_min_image B id fB
    ⟨_,⟨by linarith [pi_pos],le_rfl⟩,pos.symm ▸ ht⟩
  exact ⟨a,b,⟨h,by linarith,ra,ht,fun z hz rz ↦
    hz.1.not_ge (ma z ⟨⟨ha.trans hz.1.le,hz.2⟩,rz⟩)⟩,
    ⟨k,hb,ht,rb,fun z hz rz ↦ hz.2.not_ge (mb z ⟨⟨hz.1,hz.2.le.trans hb⟩,rz⟩)⟩⟩

-- Angles describing the same final radius can differ by a full turn.
theorem Disk.DrawingFacts.gap {R : Set ℂ} {a b c d : ℝ}
    (ab : Consecutive R a b) (cd : Consecutive R c d) (eq : ray b = ray d) :
    ray a = ray c ∧ ∀ p r, sector p r a b ⊆ sector p r c d := by
  have shift (t) : ray (t + (d-b)) = ray t := by
    have h : ray (d-b) = 1 := by
      apply mul_left_cancel₀ (show ray b ≠ 0 from Complex.exp_ne_zero _)
      rw [← Disk.DrawingFacts.ray_add, add_sub_cancel, mul_one, eq]
    rw [Disk.DrawingFacts.ray_add,h,mul_one]
  have ab' := ab.1
  have cd' := cd.1
  have ac : a + (d-b) = c := by
    rcases lt_trichotomy (a+(d-b)) c with lt | e | gt
    · exact (ab.2.2.2.2 (c-(d-b)) ⟨by linarith,by linarith⟩
        (by rw [← shift (c-(d-b)), sub_add_cancel]; exact cd.2.2.1)).elim
    · exact e
    · exact (cd.2.2.2.2 _ ⟨gt,by linarith⟩ (by rw [shift]; exact ab.2.2.1)).elim
  refine ⟨by rw [← ac, shift], ?_⟩
  rintro p r z ⟨t,⟨lo,hi⟩,s,hs,rfl⟩
  exact ⟨t+(d-b),⟨by linarith,by linarith⟩,s,hs,by rw [shift]⟩

theorem Disk.DrawingFacts.sector {p : ℂ} {a b r : ℝ}
    (ab : a < b) (hr : 0 < r) : (sector p r a b).Nonempty := by
  obtain ⟨t,ht⟩ := exists_between ab
  obtain ⟨s,hs⟩ := exists_between hr
  exact ⟨_,t,ht,s,hs,rfl⟩

theorem planeLocalStructure_aux_arg (h : x ≠ p) :
    direction p x = ray (Complex.arg (x-p)) := by
  have scale : (↑‖x-p‖ : ℂ) * ray (Complex.arg (x-p)) = x-p := Complex.norm_mul_exp_arg_mul_I _
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr h)))).mpr ((mul_comm _ _).trans scale).symm

theorem planeLocalStructure_aux_unit (h : x ≠ p) : ‖direction p x‖ = 1 := by
  rw [planeLocalStructure_aux_arg h,ray,Complex.norm_exp_ofReal_mul_I]

theorem planeLocalStructure_aux_scale (h : x ≠ p) :
    p + ‖x-p‖ • direction p x = x := by
  rw [planeLocalStructure_aux_arg h,Complex.real_smul,ray,Complex.norm_mul_exp_arg_mul_I,
    add_sub_cancel]

theorem planeLocalStructure_aux_polar {s : ℝ} (hs : 0 < s) {u : ℂ} (hu : ‖u‖ = 1) :
    Dist.dist (p+s • u) p = s ∧ direction p (p+s • u) = u := by
  simp only [direction,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_of_nonneg hs.le]
  exact ⟨trivial,by rw [Complex.real_smul,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]⟩

theorem planeLocalStructure_aux_along {s : ℝ} (hs : 0 < s) (h : x ≠ p) :
    direction p (p+s • (x-p)) = direction p x := by
  have hp : 0 < ‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have eq : x-p = ‖x-p‖ • direction p x := by
    rw [sub_eq_iff_eq_add',eq_comm]
    exact planeLocalStructure_aux_scale h
  have ht := (planeLocalStructure_aux_polar (p := p) (mul_pos hs hp)
    (planeLocalStructure_aux_unit h)).2
  rwa [mul_smul,← eq] at ht

theorem planeLocalStructure_aux_open (h : p ∈ openSegment ℝ x y) (ne : x ≠ y) :
    x ≠ p ∧ y ≠ p ∧ direction p y = direction x y ∧ direction p x = -direction p y := by
  have hp : x ≠ p := by rintro rfl; exact ne (left_mem_openSegment_iff.mp h)
  have hq : y ≠ p := by rintro rfl; exact ne (right_mem_openSegment_iff.mp h)
  have eq {a b : ℂ} (ab : a ≠ b) (mem : p ∈ openSegment ℝ a b) :
      direction p b = direction a b := by
    rw [openSegment_eq_image'] at mem
    obtain ⟨t,ht,rfl⟩ := mem
    have e : b - (a + t • (b-a)) = (1-t) • (b-a) := by module
    unfold direction
    rw [e]
    simpa only [direction,add_sub_cancel_left] using
      (planeLocalStructure_aux_along (sub_pos.mpr ht.2) ab.symm)
  refine ⟨hp,hq,eq ne h,?_⟩
  rw [eq ne.symm (by rw [openSegment_symm]; exact h),eq ne h]
  simp only [direction,← neg_sub y x,norm_neg,neg_div]

open Filter Topology

variable {X : Set ℂ} {R : Set ℂ}

variable {V E : Type} {G : PlaneWall.Graph V E} {v : V → ℂ} {P : E → PolygonalPath}

theorem Disk.DrawingFacts.simple (h : PlaneWall.Drawing G v P) (e : E) :
    1 ≤ (P e).n ∧ (P e).Simple (G e false = G e true) ∧
      (G e false = G e true → 3 ≤ (P e).n) := by
  have he := (h.2 e).2.2
  split at he
  · rename_i eq
    exact ⟨le_trans (by decide) he.1, by simpa [eq] using he.2.2, fun _ ↦ he.1⟩
  · rename_i ne
    exact ⟨he.1, by simpa [ne] using he.2.2.2.2, fun eq ↦ (ne eq).elim⟩

theorem Disk.DrawingFacts.bend (h : PlaneWall.Drawing G v P) (e : E) {q : V}
    (hq : q ∈ Set.range (G e)) : v q ∈ (P e).bends := by
  obtain ⟨b,rfl⟩ := hq
  cases b
  · exact ⟨0,Nat.zero_le _,(h.2 e).1⟩
  · exact ⟨_,Set.mem_Iic.mpr le_rfl,(h.2 e).2.1⟩

theorem Disk.DrawingFacts.closed (h : PlaneWall.Drawing G v P) (e : E)
    (eq : G e false = G e true) : (P e).w (P e).n = (P e).w 0 := by
  rw [(h.2 e).1, (h.2 e).2.1, eq]

theorem Disk.DrawingFacts.meet {s t : PlaneWall.Segment}
    (ends : ∀ z ∈ linePart s ∩ linePart t, z ∈ ({s.1,s.2} ∩ {t.1,t.2} : Set ℂ)) :
    Disjoint (linePart s) (linePart t) ∨
    ∃ z ∈ ({s.1,s.2} ∩ {t.1,t.2} : Set ℂ), linePart s ∩ linePart t = {z} := by
  by_cases h : Disjoint (linePart s) (linePart t)
  · exact .inl h
  obtain ⟨z,hz⟩ := Set.not_disjoint_iff_nonempty_inter.mp h
  refine .inr ⟨z, ends z hz, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hz)⟩
  intro w hw
  by_contra ne
  change w ≠ z at ne
  have hm := ends (midpoint ℝ w z)
    ⟨(convex_segment s.1 s.2).midpoint_mem hw.1 hz.1,
     (convex_segment t.1 t.2).midpoint_mem hw.2 hz.2⟩
  have a : midpoint ℝ w z ≠ w := by simp [ne]
  have b : midpoint ℝ w z ≠ z := by simp [ne]
  have hw' := (ends w hw).1
  have hz' := (ends z hz).1
  have hm' := hm.1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw' hz' hm'
  grind

theorem Disk.DrawingFacts.parts [Fintype E] (h : PlaneWall.Drawing G v P) :
    CommonEnds (drawingParts P) := by
  intro s hs t ht ne
  obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp ht
  by_cases eq : e = f
  · subst f
    obtain ⟨_,simple,size⟩ := Disk.DrawingFacts.simple h e
    exact Disk.DrawingFacts.common simple size (Disk.DrawingFacts.closed h e) s he t hf ne
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
  replace hi := Finset.mem_range.mp hi
  replace hj := Finset.mem_range.mp hj
  apply Disk.DrawingFacts.meet
  intro z hz
  obtain ⟨q,hq,rfl⟩ := h.1.2.2 e f eq
    ⟨Disk.DrawingFacts.piece hi hz.1,Disk.DrawingFacts.piece hj hz.2⟩
  exact ⟨Disk.DrawingFacts.atEnd (Disk.DrawingFacts.simple h e).2.1 hi hz.1
    (Disk.DrawingFacts.bend h e hq.1) (Disk.DrawingFacts.closed h e),
    Disk.DrawingFacts.atEnd (Disk.DrawingFacts.simple h f).2.1 hj hz.2
      (Disk.DrawingFacts.bend h f hq.2) (Disk.DrawingFacts.closed h f)⟩

theorem Disk.DrawingFacts.segments [Fintype E] (h : PlaneWall.Drawing G v P) :
    ∀ s ∈ drawingParts P, s.1 ≠ s.2 := by
  intro s hs
  obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hs
  exact Disk.DrawingFacts.nonzero (Disk.DrawingFacts.simple h e).2.1 s he

theorem planeLocalStructure_aux_nonbend {c : Prop} (h : C.Simple c)
    (cl : c → C.w C.n = C.w 0) {i : ℕ} (hi : i < C.n)
    (hp : p ∈ openSegment ℝ (C.w i) (C.w (i+1))) : p ∉ C.bends := by
  obtain ⟨a,b,_⟩ := planeLocalStructure_aux_open hp (h.1 _ hi)
  exact fun bend ↦ (Disk.DrawingFacts.atEnd h hi (openSegment_subset_segment _ _ _ hp)
    bend cl).elim (Ne.symm a) (Ne.symm b)

end
end GroupOptimization.DeltaModularIP
end
