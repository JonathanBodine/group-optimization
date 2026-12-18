module

public import GroupOptimization.Statements.FenceClosure
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma

/-!
# A cylindrical wall from two intersecting linkages

All indices start at zero. The elementary wall uses the rows, cyclic column
order and spoke directions of `GroupOptimization.FenceClosure.CylindricalGrid`.

In the linkage proof, DirectedPaths's residual ordering guides the choice of pivots.
The active or finished pieces supply ordered traversals for FenceTraversals. The anchors
give walks of congestion at most seven, so Menger supplies the returns for
OuterReturns. In the resulting grid of order `2*q`, pairing consecutive rings yields
an order-`q` wall subdivision, which lifts back through the butterfly steps.
In the other direction, suppressing subdivision vertices and contracting
the split arcs of the elementary wall recovers the grid of the same order.
-/

@[expose] public section

namespace GroupOptimization.LinkageWall

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure

universe u v

/-- The outgoing half has index 1 on the interior rows and 0 on the boundary
rows. The incoming half always has index 0. -/
def lastHalf {q : ℕ} (row : Fin q) : ℕ :=
  if 0 < row.val ∧ row.val + 1 < q then 1 else 0

/-- A grid crossing together with its half index. A boundary crossing has a
single vertex serving both directions. An interior crossing has two vertices. -/
abbrev WallVert (q : ℕ) :=
  (c : Fin q × Fin (2 * q)) × Fin (lastHalf c.1 + 1)

/-- Attachment of the grid arcs entering crossing `c`. -/
def inNail {q : ℕ} (c : Fin q × Fin (2 * q)) : WallVert q :=
  ⟨c, 0⟩

/-- Attachment of the grid arcs leaving crossing `c`. -/
def outNail {q : ℕ} (c : Fin q × Fin (2 * q)) : WallVert q :=
  ⟨c, Fin.last (lastHalf c.1)⟩

/-- The elementary wall. Within a crossing the only possible arc is from
half 0 to half 1. Every original grid arc leaves the outgoing nail and enters
the incoming nail. Thus rings run in increasing order modulo `2*q`, and between
successive rows even columns point down (increasing row) and odd columns up. -/
def CylindricalWall (q : ℕ) : Digraph (WallVert q) where
  Adj x y :=
    (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨
    ((CylindricalGrid q).Adj x.1 y.1 ∧ x = outNail x.1 ∧ y = inNail y.1)

/-- A directed subdivision of a loopless pattern `H` in the host `D`. Each pattern
arc has a simple path with at least one arc. Its interior consists of all
positions strictly between its endpoints. Distinct arc paths can meet only
at the images of their shared endpoints. The host may contain extra arcs. -/
structure Subdivision {U : Type u} {V : Type v} (H : Digraph U) (D : Digraph V) where
  branch : U ↪ V
  arcPath : ∀ {a b : U}, H.Adj a b → DirPath D
  endpoints : ∀ {a b} (e : H.Adj a b),
    (arcPath e).start = branch a ∧ (arcPath e).finish = branch b
  positiveLength : ∀ {a b} (e : H.Adj a b), 2 ≤ (arcPath e).verts.length
  avoidsBranch : ∀ {a b} (e : H.Adj a b) (c : U),
    branch c ∉ (arcPath e).verts.tail.dropLast
  disjointInteriors : ∀ {a b c d} (e : H.Adj a b) (f : H.Adj c d), (a, b) ≠ (c, d) →
    (arcPath e).verts.tail.dropLast.Disjoint (arcPath f).verts.tail.dropLast

/-- An order-`q` wall subdivision with its indexed branch vertices and arc paths. -/
abbrev WallSubdivision {V : Type v} (D : Digraph V) (q : ℕ) :=
  Subdivision (CylindricalWall q) D

/-- There are `z` distinct members of `P` and at least `n` distinct members of
`Q`, with a shared vertex for every pair drawn from the two chosen sets. -/
def CommonContacts {V : Type u} {D : Digraph V} {p r : ℕ}
    (P : Linkage D p) (Q : Linkage D r) (z n : ℕ) : Prop :=
  ∃ (I : Finset (Fin p)) (J : Finset (Fin r)), I.card = z ∧ n ≤ J.card ∧
    ∀ i ∈ I, ∀ j ∈ J, ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts

end GroupOptimization.LinkageWall
