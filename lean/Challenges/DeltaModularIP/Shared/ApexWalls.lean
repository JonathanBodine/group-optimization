module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Shared.Drawings
public import Challenges.DeltaModularIP.Shared.Walls
public import Challenges.DeltaModularIP.Shared.Disks

/-!
# The central wall and its pieces in the proof of Theorem 8.14

The preparation and the separation statements of Appendix D.7 use the same
central square, compressed pieces, supports and four flat walls.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function
open scoped Classical

namespace PlaneWall

variable {V E : Type} {G : Graph V E}

/-- Step 2. The odd-charge dichotomy on the current square. In Step 1, `readsPart T P Q`
is the full support of P(T_Q), possibly including v₀. The vertices read after grounding
are this support minus v₀. Since every Pz has even weight, some charge on Q has odd
weight exactly when v₀ belongs to the full support. Activity here ignores no vertex. -/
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

/-- Theorem 8.14 (Finding a rural compass with an apex), Step 3. Keep every subedge of
each subdivided path whose initial wall vertex belongs to the square, together with every
coordinate of every part active on the square. -/
def squareLabels (H : Wall G) (T : BinarySpace E)
    (P : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) (S : Set Point) :=
  (⋃ l ∈ {l ∈ links H.h | l.1 ∈ S}, H.path l) ∪
    ⋃₀ {Q ∈ parts H T | (active H T P Q ∅ ∩ S).Nonempty}

/-- Theorem 8.14, Steps 1–3. A term of the current subsequence, after refinement
and the sparse or dense choice. Vtx consists of all vertices of H. G is used
only on subedges, T is zero on them, and only the restriction of P to T matters.
The margins and locality established before (L) are derived, together with the
charge dichotomy, in the construction of Theorem 8.14 (Disk.apexPreparations). -/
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

/-- Step 1. Set the grounded coordinate of Pz to zero to represent the charge P̄z.
As z ranges over T_Q, the union of these supports is `readsPart T P Q` minus v₀. -/
def Central.charge (z : A.E → ZMod 2) := ({A.H.vertex A.o}ᶜ : Set A.Vtx).indicator (A.P z)

/-- Step 3. Use coordinates local to Hc for all locations. -/
def Central.loc (e : A.R) : Set Point :=
  A.Hc.location e.val ∪
    {u ∈ sites A.Hc.h | ∃ Q ∈ A.retained, e.val ∈ Q ∧
      A.d + u ∈ active A.H A.T A.P Q {A.H.vertex A.o}}

/-- Claim 1. Read a vector on E_R as a vector on E extended by zero. -/
def Central.extend (x : A.R → ZMod 2) (e : A.E) : ZMod 2 :=
  if he : e ∈ A.R then x ⟨e,he⟩ else 0

end PlaneWall

namespace PlaneWall

variable {p b α : ℕ} (A : Central p b α)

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

/-- Step 5. The scale ρ₀. -/
def scale (α : ℕ) : ℝ := 100 * α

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

end PlaneWall

namespace PlaneWall

variable {p b α : ℕ} (A : Central p b α)

/-! ## Theorem 8.14, Steps 6–11. Pieces and their supports -/

/-- Step 6. The elementary vectors of the orthogonal complement of the direct
sum of the sections on the groups. -/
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

/-- Step 7. The exposed reading χ(x). The index `.inl e` keeps the untagged coordinate
`e`. The index `.inr ⟨i,j⟩` selects mark `j` of device `i`. Its value is `j.val ζ`, where
ζ lifts the class of x on that device's piece. For j = f ∘ π this gives f of the class. -/
def Exposes {I J : Type} (U : BinarySpace I) (D : Compression I J)
    (π : ∀ i, (Fin 2 → ZMod 2) →ₗ[ZMod 2] PieceClasses U (deviceSet D i))
    (x : I → ZMod 2) (y : J → ZMod 2) : Prop :=
  (∀ e, y (D.coord (.inl e)) = x e.val) ∧
  ∀ i, let Y := deviceSet D i
       ∃ (hx : (fun e : Y ↦ x e.val) ∈ proj U Y) (ζ : Fin 2 → ZMod 2),
         coset (proj U Y) (sect U Y) ⟨_,hx⟩ = π i ζ ∧
         ∀ j : (D.device i).marks, y (D.coord (.inr ⟨i,j⟩)) = j.val ζ

/-- Steps 6–7. Polarity, small groups and the compression data. The equality
with the image of χ defines V̄₀ independently of the expansion assertion in Claim 4.
Theorem 8.14 (Disk.apexPreparations) supplies such choices for large central walls. -/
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

end PlaneWall

namespace PlaneWall

variable {p b α : ℕ}

/-- Step 9. The diameter bound θ, with c_w = 6·130² and m_b = c_w + 3. -/
def theta (α : ℕ) : ℝ := 36 * (6 * 130^2 + 3 + 1) * scale α

/-- Step 9. All wall vertices at which a piece is located. -/
def Central.locations (A : Central p b α) (Y : Set A.R) := ⋃ e ∈ Y, A.loc e

end PlaneWall

namespace PlaneWall

variable {V E : Type} {G : Graph V E}
variable {p b α : ℕ} {A : Central p b α} (P : Pieces A)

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
of Step 8 and the disk and bands chosen in Step 10. Theorem 8.14
(Disk.apexPreparations) gives a uniform exclusion bound and eventual fit. -/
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

end PlaneWall

namespace PlaneWall

variable {p b α : ℕ} {A : Central p b α} {P : Pieces A} {p' : ℕ} (S : Supports P p')

/-- Step 12. Four flat dividing subwalls of the same even height, chosen
inside the support of the disk. `Wall.h` counts rows, so a subwall of height `h` has
order `h+1` and the host has height `H'.h - 1`. Γˣ keeps the edges of H' through
deleted vertices. Theorem 8.14 (Disk.apexPreparations) derives availability
of these subwalls with a band meeting X in at most one vertex. -/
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

variable (P)

/-- Step 12. Inner pieces exclude the pieces of the band itself. -/
def Pieces.inner (U : Region) :=
  {Y ∈ P.family \ P.regionPieces U | Y ⊆ inside A U.middle}

/-- Step 12. Outer pieces exclude the pieces of the band itself. -/
def Pieces.outer (U : Region) :=
  {Y ∈ P.family \ P.regionPieces U | Y ⊆ outside A U.middle}

end PlaneWall

namespace PlaneWall

variable {p b α : ℕ} {A : Central p b α} {P : Pieces A} {p' : ℕ} {S : Supports P p'}
variable (F : FlatWalls S)

/-- Step 12. V_in consists of vertices off the band incident with inner edges. -/
def FlatWalls.Vin :=
  ends S.Γ (P.exposed (P.inner F.bandA)) \ ends S.Γ (P.supportEdges F.bandA)

/-- Step 12. Vertex set of Kⱼ⁺ in Γˣ. -/
def FlatWalls.plus (j : Fin 4) := (F.H j).compass (F.remaining ∪ F.H'.edges)

end PlaneWall

end GroupOptimization.DeltaModularIP
