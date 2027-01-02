module

public import Challenges.DeltaModularIP.SignedGraphs
public import Challenges.GroupConstrainedIP.GainGraphs
public import Challenges.DeltaModularIP.Shared.PortWalks
public import Challenges.DeltaModularIP.Shared.Words

/-!
# Appendix J. The zero-label fence and the return network

The double cover uses the arc-indexed walks and paths of Paper II. The edge identity
stays fixed when a potential changes its label. We describe both grids by the paths
of their crossings and gaps. This keeps whole crossings when rows are trimmed and
distinguishes the two nails of a subdivided crossing.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Fence

open GainGraphs SignedGraph
open scoped Classical

variable {V E G : Type} [AddCommGroup G] [Fintype G] {H : SignedGraph V E}

/-! ## J.1. Setting and terms -/

/-- The setting of (J.1). The deletion budget b is nonnegative. -/
structure Parameters (G : Type) [AddCommGroup G] [Fintype G] where
  b : ℕ
  size : 2 ≤ Fintype.card G

namespace Parameters

variable (p : Parameters G)

/-- (J.1). Lemma J.6(b) guarantees linkage between any ν inputs and any ν outputs for ν ≤ j_*. -/
def jStar (_ : Parameters G) := 2 * (Fintype.card G - 1)

/-- (J.1). Number of deletions allowed when finding switches. -/
def m := 10 * (p.b + 2)

/-- (J.1). Minimum buffer, box and margin width. -/
def cL := 100 * (p.m + p.jStar + 2)

/-- (J.1). Bound on the number of walk families. -/
def T (_ : Parameters G) := Fintype.card G * (Fintype.card G - 1) + 2

/-- (J.1). Number of pieces retained per family. -/
def M := 100000 * (Fintype.card G + 1) * (p.m + 2) ^ 2

/-- (J.1). Required number of walks per family and budget of the nail property. -/
def P := 10 * Fintype.card G * (p.T + 1) * (p.M + 1)

/-- (J.1). Size of the separated family of usable boxes. -/
def cN := 10 * p.T * p.M + 10

/-- (J.1). Rootedness tests deletions of fewer than s vertices. -/
def s := p.P + 2 * p.m + 3

end Parameters

export SignedCycles (Loopless State)

/-! ### Alternating fences and walls

Cells are indexed from zero, with horizontal index first. Thus rows 1, 3, … of
the paper and spokes 0, 2, … both run toward increasing vertical index. A wall
wraps around in the first coordinate. In either grid a whole line is obtained
by traversing its crossings and the gaps between them in order.
-/

/-- Appendix J.1. The two shapes of grid in Appendix J.2. -/
inductive Shape where
  | fence
  | wall
  deriving DecidableEq

/-- Appendix J.1. A crossing is specified by its horizontal and vertical lines. -/
abbrev Cell (r w : ℕ) := Fin r × Fin w

/-- Appendix J.1. Consecutive crossings in traversal order along a horizontal line. -/
def Across {r w : ℕ} (u v : Cell r w) :=
  u.1 = v.1 ∧ if u.1.val % 2 = 0 then u.2.val + 1 = v.2.val else v.2.val + 1 = u.2.val

/-- Appendix J.1. Consecutive crossings down a column or around a ring. -/
def Down {r w : ℕ} (shape : Shape) (u v : Cell r w) :=
  u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨
    (shape = .wall ∧ u.1.val + 1 = r ∧ v.1.val = 0))

/-- Appendix J.1. One gap from a sending nail to the next receiving nail. -/
structure Gap (shape : Shape) (r w : ℕ) where
  src : Cell r w
  dst : Cell r w
  follows : Across src dst ∨ Down shape src dst

/-- Appendix J.1. The states of a directed path, including both nails. -/
def sites (L : ArcPath (cover H)) : Set (State V) := {x | x ∈ L.toWalk.verts}

/-- Appendix J.1. Remove both end states to take the interior. -/
def interior (L : ArcPath (cover H)) := sites L \ {L.start, L.finish}

/-- Appendix J.1. A path in the specified one-state subgraph, possibly a single state. -/
def InSheet (Ξ : OneState H) (L : ArcPath (cover H)) :=
  sites L ⊆ Ξ.states ∧ ∀ a ∈ L.arcs, a ∈ Ξ.arcs

/-- Appendices J.1–J.2. A trimmed alternating fence or a subdivision of the
elementary cylindrical wall. A crossing is a single common directed path. There
are no initial or final extensions. Gap interiors are new and pairwise disjoint.
Only the first and last rings of a wall have one-vertex crossings. -/
structure Grid (Ξ : OneState H) (shape : Shape) (r w : ℕ) where
  rows : 0 < r
  cols : 0 < w
  dimensions : shape = .wall → r = 2 * w ∧ 2 ≤ w
  ξ : Cell r w → ArcPath (cover H)
  gap : Gap shape r w → ArcPath (cover H)
  crossings : ∀ u, InSheet Ξ (ξ u)
  split : shape = .wall → ∀ u, (ξ u).arcs = [] ↔ u.2.val = 0 ∨ u.2.val + 1 = w
  apart : Pairwise fun u v ↦ Disjoint (sites (ξ u)) (sites (ξ v))
  links : ∀ d, InSheet Ξ (gap d) ∧ (gap d).arcs ≠ [] ∧
    (gap d).start = (ξ d.src).finish ∧ (gap d).finish = (ξ d.dst).start
  fresh : ∀ d u, Disjoint (interior (gap d)) (sites (ξ u))
  separate : Pairwise fun d e ↦ Disjoint (interior (gap d)) (interior (gap e))

variable {Ξ : OneState H} {shape : Shape} {r w w' Q t : ℕ}

/-- Appendix J.1. Rows and columns in a trimmed alternating fence. -/
abbrev Alternating (Ξ : OneState H) (r w : ℕ) := Grid Ξ .fence r w

/-- Appendix J.1. Arcs spanned by a set of crossings include exactly the gaps
joining two of them. Use one row or column for a line and all cells for the grid. -/
def Grid.arcs (F : Grid Ξ shape r w) (S : Set (Cell r w)) : Set (E × Bool) :=
  {a | (∃ u ∈ S, a ∈ (F.ξ u).arcs) ∨
    ∃ d, d.src ∈ S ∧ d.dst ∈ S ∧ a ∈ (F.gap d).arcs}

/-- Appendix J.1. States of the indicated crossings and the gaps between them. -/
def Grid.states (F : Grid Ξ shape r w) (S : Set (Cell r w)) : Set (State V) :=
  {x | (∃ u ∈ S, x ∈ sites (F.ξ u)) ∨
    ∃ d, d.src ∈ S ∧ d.dst ∈ S ∧ x ∈ sites (F.gap d)}

/-- Appendix J.1. The label of the fence is zero on every arc. -/
def ZeroLabel (F : Alternating Ξ r w) (γ : E → G) :=
  ∀ a ∈ F.arcs Set.univ, γ a.1 = 0

/-- Appendix J.1. The top is the first receiving nail of the column. -/
def top (F : Alternating Ξ r w) (j : Fin w) := (F.ξ (⟨0, F.rows⟩, j)).start

/-- Appendix J.1. The bottom is the last sending nail of the column. -/
def bottom (F : Alternating Ξ r w) (j : Fin w) :=
  (F.ξ (⟨r - 1, Nat.sub_lt F.rows Nat.one_pos⟩, j)).finish

/-- Appendix J.1. The upper and lower buffers of a padded fence. -/
structure Buffers (p : Parameters G) (r : ℕ) where
  upper : ℕ
  lower : ℕ
  above : p.cL ≤ upper
  below : p.cL ≤ lower
  fit : upper + lower ≤ r

variable {p : Parameters G}

/-- Appendix J.1. An inner row lies in neither buffer. -/
def Buffers.Inner (B : Buffers p r) (i : Fin r) := B.upper ≤ i.val ∧ i.val + B.lower < r

/-- Appendix J.1. A box O uses zero-based half-open intervals [i₀,i₁), [j₀,j₁).
The validity conditions below enforce the margins. -/
structure Box where
  i₀ : ℕ
  i₁ : ℕ
  j₀ : ℕ
  j₁ : ℕ

/-- Appendix J.1. Both enlarged intervals fit and the enlarged rows are inner. -/
def Box.Valid (O : Box) (B : Buffers p r) (w : ℕ) :=
  O.i₀ + p.cL ≤ O.i₁ ∧ O.j₀ + p.cL ≤ O.j₁ ∧
  B.upper + p.cL ≤ O.i₀ ∧ O.i₁ + p.cL + B.lower ≤ r ∧
  p.cL ≤ O.j₀ ∧ O.j₁ + p.cL ≤ w

/-- Appendix J.1. Separation requires disjoint enlarged intervals in each coordinate. -/
def Separated (p : Parameters G) (O : Fin p.cN → Box) :=
  (Pairwise fun k l ↦ Disjoint (Set.Ico ((O k).i₀ - p.cL) ((O k).i₁ + p.cL))
    (Set.Ico ((O l).i₀ - p.cL) ((O l).i₁ + p.cL))) ∧
  (Pairwise fun k l ↦ Disjoint (Set.Ico ((O k).j₀ - p.cL) ((O k).j₁ + p.cL))
    (Set.Ico ((O l).j₀ - p.cL) ((O l).j₁ + p.cL)))

/-- Appendix J.1. The crossings inside a box. -/
def Box.cells (O : Box) (r w : ℕ) : Set (Cell r w) :=
  {u | u.1.val ∈ Set.Ico O.i₀ O.i₁ ∧ u.2.val ∈ Set.Ico O.j₀ O.j₁}

/-- Appendix J.1. Vertices of the box include the gaps joining box crossings. -/
def boxVertices (F : Alternating Ξ r w) (O : Box) := Prod.fst '' F.states (O.cells r w)

/-- Appendix J.1. A vertical gap crosses into or out of the box. -/
def Box.Link (O : Box) (d : Gap .fence r w) :=
  Down .fence d.src d.dst ∧
    ((d.src ∈ O.cells r w ∧ d.dst ∉ O.cells r w) ∨ (d.src ∉ O.cells r w ∧ d.dst ∈ O.cells r w))

/-- Appendix J.1. Forbidden sites include the link interiors and exclude the outer nails. -/
def forbidden (F : Alternating Ξ r w) (O : Box) : Set V :=
  boxVertices F O ∪ {v | ∃ d, O.Link d ∧ v ∈ Prod.fst '' interior (F.gap d)}

/-- Appendix J.1. Standard boxes have side c_L and equal buffer sizes τ. -/
def standardBox (p : Parameters G) (τ : ℕ) (k : Fin p.cN) : Box :=
  let z := 3 * p.cL * k.val
  ⟨τ + z + p.cL, τ + z + 2 * p.cL, z + p.cL, z + 2 * p.cL⟩

/-- Appendix J.1. A bottom or top switch starts at a member of the indicated set
and finishes at the mate of a member, avoiding both X and the forbidden sites. -/
def Switch (H : SignedGraph V E) (Y : Set V) (S : Set (State V)) :=
  ∃ x ∈ S, ∃ y ∈ S, Reaches H Y x (mate y)

/-- Appendix J.1. Both switches exist under every deletion of at most m vertices. -/
def Usable (p : Parameters G) (F : Alternating Ξ r w) (O : Box) :=
  ∀ X : Finset V, X.card ≤ p.m →
    let Y := (X : Set V) ∪ forbidden F O
    Switch H Y (Set.range (bottom F)) ∧ Switch H Y (Set.range (mate ∘ top F))

/-- Appendix J.1. After deleting at most k vertices, some receiving or sending nail
of an inner-row crossing communicates with Ω_X. -/
def NailProperty (F : Alternating Ξ r w) (B : Buffers p r) (Ω : Finset V → Set (State V)) (k : ℕ) :=
  ∀ X : Finset V, X.card ≤ k → ∃ u : Cell r w, B.Inner u.1 ∧
    (WithComponent H Ω X (F.ξ u).start ∨ WithComponent H Ω X (F.ξ u).finish)

/-- Appendix J.1. A wall subdivision has 2Q spokes and Q rings. -/
abbrev Wall (Ξ : OneState H) (Q : ℕ) := Grid Ξ .wall (2 * Q) Q

/-- Appendix J.1. Under each deletion of fewer than s vertices some whole
surviving ring of the subdivision lies in the chosen component. -/
def Rooted (p : Parameters G) (W : Wall Ξ Q) (Ω : Finset V → Set (State V)) :=
  ∀ X : Finset V, X.card < p.s → ∃ j : Fin Q,
    ∀ x ∈ W.states {u | u.2 = j}, x.1 ∉ X ∧ x ∈ Ω X

/-- Lemma J.2. Keep the indicated columns in order, with all their crossings.
In a directed path the subpath between its first and last retained nails is
unique, so containment of line arcs and equality of crossings specify trimming. -/
def Trimmed (F : Alternating Ξ r w') (j : Fin w ↪o Fin w') (F' : Alternating Ξ r w) :=
  (∀ i k, F'.ξ (i, k) = F.ξ (i, j k)) ∧
  (∀ i : Fin r, F'.arcs {u | u.1 = i} ⊆ F.arcs {u | u.1 = i}) ∧
  (∀ k : Fin w, F'.arcs {u | u.2 = k} ⊆ F.arcs {u | u.2 = j k})

/-! ## J.2. Grids, atoms and walk families -/

/-- Appendix J.2. An atom stores its vertices and its two incident cells.
Both cells agree for a crossing atom. The first is the assigned pair. -/
structure Atom (V : Type) (r w : ℕ) where
  src : Cell r w
  dst : Cell r w
  vertices : Set V

/-- Appendix J.2. Empty interiors contribute no atom. Equal nails give a single
atom since the atoms form a set. -/
def Grid.atoms (F : Grid Ξ shape r w) : Set (Atom V r w) :=
  {a | a.vertices.Nonempty ∧
    ((∃ u, a = ⟨u, u, {(F.ξ u).start.1}⟩ ∨ a = ⟨u, u, {(F.ξ u).finish.1}⟩ ∨
      a = ⟨u, u, Prod.fst '' interior (F.ξ u)⟩) ∨
    ∃ d, a = ⟨d.src, d.dst, Prod.fst '' interior (F.gap d)⟩)}

/-- Appendix J.2. Marking uses inner rows for a padded fence and the middle
rings, excluding c_L rings at each end, for a wall. -/
inductive Zone (p : Parameters G) (r : ℕ) : Shape → Type where
  | inner (B : Buffers p r) : Zone p r .fence
  | middle : Zone p r .wall

/-- Appendix J.2. The cell lies in the marking region. -/
def Zone.Contains (Z : Zone p r shape) (u : Cell r w) : Prop :=
  match Z with
  | .inner B => B.Inner u.1
  | .middle => p.cL ≤ u.2.val ∧ u.2.val + p.cL < w

/-- Appendix J.2. All incident indices in the relevant coordinate must qualify. -/
def markingAtoms (F : Grid Ξ shape r w) (Z : Zone p r shape) :=
  {a ∈ F.atoms | Z.Contains a.src ∧ Z.Contains a.dst}

/-- Appendix J.2. Inner nails as vertices of H, allowing either state at a walk end. -/
def InnerNail (F : Grid Ξ shape r w) (Z : Zone p r shape) (v : V) :=
  ∃ u, Z.Contains u ∧ (v = (F.ξ u).start.1 ∨ v = (F.ξ u).finish.1)

/-- Appendix J.2. A walk family counts visits to each state with multiplicity,
including both terminal positions. Indices distinguish members of the family. -/
structure WalkFamily (F : Grid Ξ shape r w) (Z : Zone p r shape) where
  size : ℕ
  walk : Fin size → Walk (cover H)
  positive : ∀ i, (walk i).arcs ≠ []
  start : ∀ i, InnerNail F Z (walk i).start.1
  finish : ∀ i, InnerNail F Z (walk i).finish.1
  visits : ∀ x, ∑ i, (walk i).verts.count x ≤ Fintype.card G

/-- Appendix J.2. A split position in W is a visit to a marking atom.
Position zero is the starting state. -/
def SplitPosition (A : Set (Atom V r w)) (W : Walk (cover H)) (i : ℕ) :=
  ∃ x, W.verts[i]? = some x ∧ ∃ a ∈ A, x.1 ∈ a.vertices

/-- Appendix J.2. The subwalk η from position i to position j uses exactly
the traversals numbered i through j − 1, in order. -/
def Segment (W : Walk (cover H)) (i j : ℕ) (η : Walk (cover H)) :=
  i < j ∧ W.verts[i]? = some η.start ∧ W.verts[j]? = some η.finish ∧
    η.arcs = (W.arcs.drop i).take (j - i)

variable {F : Grid Ξ shape r w} {Z : Zone p r shape}

/-- Lemma J.3. Every allowed split, including just the two ends, has a pair of
consecutive split positions bounding a subwalk with property 𝒬. -/
def Rule (L : WalkFamily F Z) (𝒬 : Walk (cover H) → Prop) :=
  ∀ i (S : Finset ℕ), 0 ∈ S → (L.walk i).arcs.length ∈ S →
    (∀ k ∈ S, SplitPosition (markingAtoms F Z) (L.walk i) k) →
    ∃ k ∈ S, ∃ l ∈ S, (∀ j ∈ S, ¬ (k < j ∧ j < l)) ∧
      ∃ η, Segment (L.walk i) k l η ∧ 𝒬 η

/-- Appendix J.2. A piece is a subwalk between two visits to marking atoms. -/
def Piece (A : Set (Atom V r w)) (W η : Walk (cover H)) :=
  ∃ i j, SplitPosition A W i ∧ SplitPosition A W j ∧ Segment W i j η

/-- Appendix J.2. An end atom contains either terminal vertex of the piece. -/
def EndAtom (η : Walk (cover H)) (a : Atom V r w) :=
  η.start.1 ∈ a.vertices ∨ η.finish.1 ∈ a.vertices

/-- Lemma J.3. The marked marking atoms and M pieces from distinct members of
each family. Part (a) applies at every visit. Part (b) compares pieces across
all families, allowing a piece to begin and end in the same atom. -/
structure Marking (L : Fin t → WalkFamily F Z) (𝒬 : Fin t → Walk (cover H) → Prop) where
  marked : Finset (Atom V r w)
  eligible : ↑marked ⊆ markingAtoms F Z
  bound : marked.card ≤ 2 * t * p.M
  pick : ∀ u, Fin p.M ↪ Fin (L u).size
  η : Fin t → Fin p.M → Walk (cover H)
  piece : ∀ u k, Piece (markingAtoms F Z) ((L u).walk (pick u k)) (η u k)
  property : ∀ u k, 𝒬 u (η u k)
  covered : ∀ u k, ∀ x ∈ (η u k).verts, ∀ a ∈ markingAtoms F Z,
    x.1 ∈ a.vertices → a ∈ marked
  unique : ∀ u k v l, ∀ a ∈ F.atoms, EndAtom (η u k) a → EndAtom (η v l) a →
    u = v ∧ k = l

/-- Lemma J.4. The indices incident with an atom in one coordinate. -/
def incident {I : Type} (coord : Cell r w → I) (a : Atom V r w) : Set I :=
  {coord a.src, coord a.dst}

/-- Lemma J.4. Dirt is computed on the whole grid, including all buffers. -/
def dirty (F : Grid Ξ shape r w) (X : Finset V) {I : Type} (coord : Cell r w → I) :=
  {i | ∃ a ∈ F.atoms, (a.vertices ∩ (X : Set V)).Nonempty ∧ i ∈ incident coord a}

/-- Lemma J.4. Spokes have cyclic distance. All other indices use ordinary distance. -/
def horizontalDistance (shape : Shape) (i k : Fin r) :=
  let d := Nat.dist i.val k.val
  if shape = .wall then min d (r - d) else d

/-- Lemma J.4. The assigned cell has dirt within distance three in both coordinates. -/
def Spoiled (F : Grid Ξ shape r w) (X : Finset V) (a : Atom V r w) :=
  (∃ i ∈ dirty F X Prod.fst, horizontalDistance shape a.src.1 i ≤ 3) ∧
  (∃ j ∈ dirty F X Prod.snd, Nat.dist a.src.2.val j.val ≤ 3)

/-- Lemma J.4(b). For one coordinate, every clean index protects all incident
atoms as well as the entire line with that index. -/
def CleanLines (F : Grid Ξ shape r w) (X : Finset V) {I : Type} (coord : Cell r w → I) :=
  ∀ i, i ∉ dirty F X coord →
    (∀ a ∈ F.atoms, i ∈ incident coord a → Disjoint a.vertices (X : Set V)) ∧
    ∀ x ∈ F.states {u | coord u = i}, x.1 ∉ X

/-! ## J.3. The size of the rooted wall -/

/-- Lemma J.5. The least permissible order Q, with r = 2a and w' = w |G|^(4a). -/
def Parameters.wallOrder (p : Parameters G) (a w : ℕ) :=
  let w' := w * Fintype.card G ^ (4 * a)
  max (2 * p.s + 2 * p.cL + 1)
    (2 * p.cL + (10 * p.M + 10) * max (2 * a + 1 + 2 * p.cL) (w' + 2 * p.cL))

/-- Lemma J.5. All states and arcs of the fence belong to the given subdivision. -/
def InWall (F : Alternating Ξ r w) (W : Wall Ξ Q) :=
  F.states Set.univ ⊆ W.states Set.univ ∧ F.arcs Set.univ ⊆ W.arcs Set.univ

/-- Lemmas J.5–J.7. A separated family of c_N valid, usable boxes. -/
def UsableBoxes (F : Alternating Ξ r w) (B : Buffers p r) (O : Fin p.cN → Box) :=
  Separated p O ∧ ∀ k, (O k).Valid B w ∧ Usable p F (O k)

/-! ## J.4. Cutting at a box

The new vertex set is the disjoint union of the old vertices and the ports.
Each incoming and outgoing link of the chosen box gets one port.
The map `original` sends both new edges at each port to the edge they replace.
-/

/-- Appendix J.4. The lists A of outputs and B of inputs. -/
inductive Side where
  | A
  | B
  deriving DecidableEq

/-- Appendix J.4. Each list has one port per box column. -/
abbrev Port (O : Box) (w : ℕ) := Side × {j : Fin w // j.val ∈ Set.Ico O.j₀ O.j₁}

/-- Appendix J.4. Choose any arc of the outgoing link for each output and of
the incoming link for each input, in the prescribed column. -/
structure Cut (F : Alternating Ξ r w) (O : Box) where
  link : Port O w → Gap .fence r w
  column : ∀ z, (link z).src.2 = z.2.val
  side : ∀ z, O.Link (link z) ∧ ((link z).src ∈ O.cells r w ↔ z.1 = .A)
  arc : Port O w → E × Bool
  chosen : ∀ z, arc z ∈ (F.gap (link z)).arcs

namespace Cut

variable {F₀ : Alternating Ξ r w} {O : Box} (C : Cut F₀ O)

/-- Appendix J.4. A box grid edge is a fence edge with both ends in the box. -/
def BoxGrid (F : Alternating Ξ r w) (O : Box) (e : E) :=
  (∃ a ∈ F.arcs Set.univ, a.1 = e) ∧ H.left e ∈ boxVertices F O ∧ H.right e ∈ boxVertices F O

/-- Appendix J.4. Old edges of Ĥ exclude split edges. At a forbidden site
only box grid and link edges remain. -/
def Keep (e : E) :=
  (∀ z, (C.arc z).1 ≠ e) ∧
    ((H.left e ∉ forbidden F₀ O ∧ H.right e ∉ forbidden F₀ O) ∨ BoxGrid F₀ O e ∨
      ∃ z, ∃ a ∈ (F₀.gap (C.link z)).arcs, a.1 = e)

/-- Appendix J.4. Edges of Ĥ. A false bit selects the half y → p and true selects p → y'
in the forward orientation. -/
abbrev Edge := {e : E // C.Keep e} ⊕ (Port O w × Bool)

/-- Appendix J.4. The graph Ĥ obtained by subdivision and deletion. The port
signs are +1 then −1 and the old signs are read in the chosen arc direction. -/
def hat : SignedGraph (V ⊕ Port O w) C.Edge where
  left
    | .inl e => .inl (H.left e.val)
    | .inr (z, false) => .inl ((cover H).tail (C.arc z)).1
    | .inr (z, true) => .inr z
  right
    | .inl e => .inl (H.right e.val)
    | .inr (z, false) => .inr z
    | .inr (z, true) => .inl ((cover H).head (C.arc z)).1
  ε
    | .inl e => H.ε e.val
    | .inr (z, false) => ((cover H).tail (C.arc z)).2
    | .inr (_, true) => -1
  ε'
    | .inl e => H.ε' e.val
    | .inr (_, false) => 1
    | .inr (z, true) => -((cover H).head (C.arc z)).2

/-- Appendix J.4. Both halves at a port have label zero. -/
def hatLabel (γ : E → G) : C.Edge → G
  | .inl e => γ e.val
  | .inr _ => 0

/-- Appendix J.4. The part of a link on the box side of the chosen edge.
For an output use earlier arcs and for an input use later arcs. -/
def TowardBox (z : Port O w) (e : E) :=
  let L := (F₀.gap (C.link z)).arcs
  ∃ a ∈ L, a.1 = e ∧
    if z.1 = .A then L.idxOf a < L.idxOf (C.arc z) else L.idxOf (C.arc z) < L.idxOf a

/-- Appendix J.4. The inner part consists of the box grid and the portions
of the links between the box and the ports, including the adjacent halves. -/
def Inner : C.Edge → Prop
  | .inl e => BoxGrid F₀ O e.val ∨ ∃ z, C.TowardBox z e.val
  | .inr (z, false) => z.1 = .A
  | .inr (z, true) => z.1 = .B

/-- Appendix J.4. The exterior retains every port and deletes every old
vertex incident with an edge of the inner part. -/
def Outside : V ⊕ Port O w → Prop
  | .inr _ => True
  | .inl v => ∀ e, C.Inner e → C.hat.left e ≠ .inl v ∧ C.hat.right e ≠ .inl v

/-- Appendix J.4. The exterior Hᵉˣᵗ is the induced subgraph on the surviving vertices. -/
def exterior : SignedGraph {v // C.Outside v}
    {e : C.Edge // C.Outside (C.hat.left e) ∧ C.Outside (C.hat.right e)} where
  left e := ⟨C.hat.left e.val, e.property.1⟩
  right e := ⟨C.hat.right e.val, e.property.2⟩
  ε e := C.hat.ε e.val
  ε' e := C.hat.ε' e.val

/-- Appendix J.4. The return network 𝒩 consists of the forward arcs of the
inner edges. Both new halves are ordered from left to right in Ĥ. -/
def NetworkArc (a : C.Edge × Bool) :=
  C.Inner a.1 ∧ match a.1 with
  | .inl e => (e.val, a.2) ∈ Ξ.arcs
  | .inr _ => a.2 = true

/-- Appendix J.4. Departure at an output is forward and at an input reverse. -/
def dep (z : Port O w) : State {v // C.Outside v} :=
  (⟨.inr z, trivial⟩, if z.1 = .A then -1 else 1)

/-- Lemma J.6(a). Map both halves back to the edge from which they came. -/
def original : C.Edge → E
  | .inl e => e.val
  | .inr (z, _) => (C.arc z).1

/-- Lemma J.6(a). Contract a cycle by merging pairs of halves and omitting
the port vertices. The edge and vertex sets specify the resulting cycle up
to cyclic order and reversal. -/
def Contracts (D : C.hat.Cycle) (D' : H.Cycle) :=
  Set.range D'.edge = C.original '' Set.range D.edge ∧
    Set.range D'.vertex = {v | Sum.inl v ∈ Set.range D.vertex}

/-- Lemma J.6(a). Contraction preserves word labels, unbalanced cycles and
disjointness. Every packing bound for H holds in Ĥ and its exterior. -/
def Contraction [DecidableEq V] [DecidableEq E] (γ : E → G) :=
  (∀ S, C.hat.Word S →
    (∀ z, Sum.inr (z, false) ∈ S ↔ Sum.inr (z, true) ∈ S) ∧
    H.Word (S.image C.original) ∧
    (∑ e ∈ S.image C.original, γ e) = ∑ e ∈ S, C.hatLabel γ e) ∧
  (∀ D : C.hat.Cycle, D.Unbalanced → ∃ D' : H.Cycle, C.Contracts D D' ∧ D'.Unbalanced) ∧
  (∀ D L : C.hat.Cycle,
    Disjoint (Set.range D.vertex) (Set.range L.vertex) →
    ∃ D' L' : H.Cycle, C.Contracts D D' ∧ C.Contracts L L' ∧
      Disjoint (Set.range D'.vertex) (Set.range L'.vertex)) ∧
  ∀ q, H.PackingAtMost q → C.hat.PackingAtMost q ∧ C.exterior.PackingAtMost q

/-- Lemma J.6(b). A linkage in 𝒩 with the given inputs and outputs.
The paths start and end at forward port states. There is no prescribed pairing. -/
def Linkage (p : Parameters G) :=
  ∀ ν ≤ p.jStar, ∀ B A : Finset (Port O w),
    B.card = ν → A.card = ν → (∀ z ∈ B, z.1 = .B) → (∀ z ∈ A, z.1 = .A) →
    ∃ L : ArcLinkage (cover C.hat) ν,
      L.starts = B.image (fun z ↦ (Sum.inr z, -1)) ∧
      L.ends = A.image (fun z ↦ (Sum.inr z, -1)) ∧
      ∀ i, ∀ a ∈ (L.path i).arcs, C.NetworkArc a

/-- Lemma J.6(c). A port is intact if X misses its full subdivided column,
including both ports, both buffers and the box. -/
def Intact (F : Alternating Ξ r w) (X : Finset (V ⊕ Port O w)) (z : Port O w) :=
  (∀ x ∈ F.states {u | u.2 = z.2.val}, Sum.inl x.1 ∉ X) ∧
  (∀ z' : Port O w, z'.2 = z.2 → Sum.inr z' ∉ X)

/-- Lemma J.6(c). An exterior walk of type de and label g after deletion of X. -/
def ExteriorWalk (γ : E → G) (X : Finset (V ⊕ Port O w)) (d e : Side) (g : G) :=
  ∃ z z' : Port O w, z.1 = d ∧ z'.1 = e ∧ Intact F₀ X z ∧ Intact F₀ X z' ∧
    ∃ W : Walk (cover C.exterior), W.start = C.dep z ∧ W.finish = mate (C.dep z') ∧
      Survives W {v | v.val ∈ X} ∧ label (fun a ↦ C.hatLabel γ a.val) W = g

/-- Lemma J.6(c). Both same-list types exist. Every nontrivial character
detects a label of type AB or a sum of labels of types AA and BB. -/
def Detection (p : Parameters G) (γ : E → G) :=
  ∀ X : Finset (V ⊕ Port O w), X.card ≤ p.b →
    let walk := C.ExteriorWalk γ X
    (∃ g, walk .A .A g) ∧ (∃ g, walk .B .B g) ∧
    ∀ χ : Character G, χ ≠ 0 →
      (∃ g, walk .A .B g ∧ χ g ≠ 0) ∨
      ∃ g h, walk .A .A g ∧ walk .B .B h ∧ χ (g + h) ≠ 0

end Cut

/-! ## J.5. The anchored alternative -/

namespace Parameters

variable (p : Parameters G)

/-- Appendix J.5. Half the number of rows used in the wall alternative. -/
def a₁ := (3 * p.cL * p.cN + 2 * p.cL) / 2

/-- Appendix J.5. The column count in the wall alternative. -/
def w₁ := p.P + 1 + 3 * p.cL * p.cN

/-- Appendix J.5. The least wall order in Lemma J.5 for a₁ and w₁. -/
def Q₁ := p.wallOrder p.a₁ p.w₁

/-- (J.2). The deletion bound l uses the tower of Section 13.1, obtained by
iterating x ↦ 2^x exactly 500 times starting at max(128, Q₁). -/
def l := p.s + (p.s - 1) * (fun x : ℕ ↦ 2 ^ x)^[500] (max 128 p.Q₁)

/-- (J.2). Number of column ends used to form a bramble. -/
def v := 201 * (p.l + p.m + p.s + 1)

/-- (J.2). Number of boxes needed for the same missing switch. -/
def n₀ := 12 * p.v + 12

/-- (J.2). Width of the enlarged interval of a standard box. -/
def f := 3 * p.cL

/-- (J.2). Generating and anchoring budget n. -/
def n := 1 + p.n₀ * (p.v + 2 * p.m + 2 * p.f) +
  (Nat.factorial p.n₀ * 2 ^ p.n₀) ^ 2 * (4 * p.v + 4 * p.m + 2 * p.f + 1)

/-- Appendix J.5. Number of standard boxes after thinning. -/
def n₃ := p.cN + 2 * p.n₀

/-- Appendix J.5. Common buffer size after thinning. -/
def τ := 4 * (p.l + p.m + p.cL + 3)

/-- Appendix J.5. Half the row count r₃. The width c_L is a multiple of 100. -/
def a₃ := (2 * p.τ + 3 * p.cL * p.n₃) / 2

/-- Appendix J.5. Column count after thinning. -/
def w₃ := max (101 * p.n + 1) (3 * p.cL * p.n₃)

/-- Appendix J.5. Number of rows retained from the middle of the anchored fence. -/
def r₃ := 2 * p.a₃

/-- Appendix J.5. Initial column count before thinning. -/
def w₃' := p.w₃ * Fintype.card G ^ (4 * p.a₃)

end Parameters

/-- Lemma J.7. Count a column once if either end fails to communicate with Ω_X. -/
def Anchored (F : Alternating Ξ r w) (Ω : Finset V → Set (State V)) (n : ℕ) :=
  ∀ X : Finset V, X.card ≤ n →
    {j | ¬ (WithComponent H Ω X (top F j) ∧ WithComponent H Ω X (bottom F j))}.ncard ≤
      100 * X.card

end GroupOptimization.DeltaModularIP.Fence
