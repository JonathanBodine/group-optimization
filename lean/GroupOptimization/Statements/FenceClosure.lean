module

public import GroupOptimization.Statements.DirectedPaths
public import Mathlib.Order.RelIso.Basic

/-!
# Closing an alternating fence to a cylindrical grid

All indices start at zero. Row zero traverses columns in increasing order. An odd
first row in the one-based box convention therefore has an even index here. Position
zero on every grid ring is the first downward spoke in the one-based convention.
-/

@[expose] public section

namespace GroupOptimization.FenceClosure

open GroupOptimization.DirectedPaths

universe u v

variable {V : Type u} {D : Digraph V} {r c s n : ℕ}

/-- Every position of the subpath `A` on `P` precedes every position of `B` on `P`. -/
def PrecedesOn (P A B : DirPath D) : Prop :=
  ∀ i j : Fin P.verts.length, P.verts.get i ∈ A.verts → P.verts.get j ∈ B.verts → i < j

/-- The rows and columns are separately vertex-disjoint. Each intersection is exactly one
nonempty path, contiguous and directed the same way in both lists. Columns traverse rows
downward. Even rows traverse columns in increasing order and odd rows in decreasing order.
The actual column starts and finishes give the top and bottom, including any extensions
beyond the first and last row. -/
structure AlternatingFence (D : Digraph V) (r c : ℕ) where
  rows : Linkage D r
  cols : Linkage D c
  contact : Fin r → Fin c → DirPath D
  onRow : ∀ i j, (contact i j).IsSubpath (rows.paths i)
  onCol : ∀ i j, (contact i j).IsSubpath (cols.paths j)
  allCommon : ∀ i j x, x ∈ (rows.paths i).verts → x ∈ (cols.paths j).verts →
    x ∈ (contact i j).verts
  colOrder : ∀ j i k, i < k → PrecedesOn (cols.paths j) (contact i j) (contact k j)
  rowOrder : ∀ i j k, j < k →
    if i.val % 2 = 0 then PrecedesOn (rows.paths i) (contact i j) (contact i k)
    else PrecedesOn (rows.paths i) (contact i k) (contact i j)
  disjointEnds : ∀ j k, (cols.paths j).start ≠ (cols.paths k).finish

def AlternatingFence.UsesVertex (F : AlternatingFence D r c) (x : V) : Prop :=
  F.rows.UsesVertex x ∨ F.cols.UsesVertex x

def AlternatingFence.arcGraph (F : AlternatingFence D r c) : Digraph V :=
  F.rows.arcGraph ⊔ F.cols.arcGraph

/-- The union of the entire fence and the supplied directed walks, on precisely the
vertices they visit and with precisely the arcs they traverse. -/
def AlternatingFence.withReturns (F : AlternatingFence D r c) (W : Fin n → DirWalk D) :
    Digraph {x : V // F.UsesVertex x ∨ ∃ i, x ∈ (W i).verts} where
  Adj x y := F.arcGraph.Adj x.val y.val ∨ ∃ i, (W i).HasArc x.val y.val

/-- The vertices of the linkage paths with indices in `[first, first + count)`. -/
def blockVertices (L : Linkage D n) (first count : ℕ) : Set V :=
  {x | ∃ j : Fin n, j.val ∈ Set.Ico first (first + count) ∧ x ∈ (L.paths j).verts}

/-- The inclusive slice of `P` from its first vertex in `T` to its last vertex in `T`.
A position is retained if there is a contact at or before it and a contact at or after it. -/
def contactHull (P : DirPath D) (T : Set V) : Set V :=
  {x | ∃ a i b : Fin P.verts.length, a ≤ i ∧ i ≤ b ∧
    P.verts.get a ∈ T ∧ P.verts.get i = x ∧ P.verts.get b ∈ T}

/-- Vertex set of the box starting at row `i₀` and column `j₀`, using `2*s` consecutive
rows and `s` consecutive columns. Crop each selected path to the full interval spanned by
its contacts with the other selected family. This includes both extreme contact segments
in their entirety, on rows of either parity. -/
def CroppedBox (F : AlternatingFence D r c) (s i₀ j₀ : ℕ) : Set V :=
  {x | (∃ i : Fin r, i.val ∈ Set.Ico i₀ (i₀ + 2 * s) ∧
          x ∈ contactHull (F.rows.paths i) (blockVertices F.cols j₀ s)) ∨
       (∃ j : Fin c, j.val ∈ Set.Ico j₀ (j₀ + s) ∧
          x ∈ contactHull (F.cols.paths j) (blockVertices F.rows i₀ (2 * s)))}

/-- The `t` rings run cyclically through all `2*t` positions. Between consecutive rings
the even positions point toward the larger ring index and the odd ones toward the smaller.
For `t = 1` the two ring arcs have opposite directions and there are no inter-ring arcs. -/
def CylindricalGrid (t : ℕ) : Digraph (Fin t × Fin (2 * t)) where
  Adj x y :=
    (x.1 = y.1 ∧ y.2.val = (x.2.val + 1) % (2 * t)) ∨
    (x.2 = y.2 ∧ ((x.2.val % 2 = 0 ∧ x.1.val + 1 = y.1.val) ∨
                   (x.2.val % 2 = 1 ∧ y.1.val + 1 = x.1.val)))

/-- A contractible arc in the current graph. Its tail has this sole outgoing arc or
its head has this sole incoming arc. -/
structure ButterflyStep (G : Digraph V) where
  tail : V
  head : V
  distinct : tail ≠ head
  arc : G.Adj tail head
  degree : (∀ w, G.Adj tail w → w = head) ∨ (∀ w, G.Adj w head → w = tail)

/-- Identify the tail with the surviving head. An arc between distinct survivors exists
when an old arc had the corresponding endpoints. This deletes loops and merges parallel arcs. -/
def ButterflyStep.contract {G : Digraph V} (b : ButterflyStep G) :
    Digraph {w : V // w ≠ b.tail} where
  Adj x y := x ≠ y ∧ (G.Adj x.val y.val ∨
    (x.val = b.head ∧ G.Adj b.tail y.val) ∨ (y.val = b.head ∧ G.Adj x.val b.tail))

/-- A finite sequence of butterfly steps ending in an adjacency-preserving and
adjacency-reflecting bijection with the pattern `H`. -/
inductive ButterflyContractsTo {W : Type v} (H : Digraph W) : {U : Type u} → Digraph U → Prop where
  | iso {U : Type u} {G : Digraph U} (e : G.Adj ≃r H.Adj) : ButterflyContractsTo H G
  | step {U : Type u} {G : Digraph U} (b : ButterflyStep G)
      (rest : ButterflyContractsTo H b.contract) : ButterflyContractsTo H G

/-- Some subgraph of `D` contracts to the loopless pattern `H`. Choosing its vertex set
and then its arcs permits both vertex deletion and arc deletion before the first step. -/
def HasButterflyMinor {W : Type v} (D : Digraph V) (H : Digraph W) : Prop :=
  ∃ (S : Set V) (G : SimpleDigraph S), (∀ x y : S, G.val.Adj x y → D.Adj x.val y.val) ∧
    ButterflyContractsTo H G.val

/-- The walks have distinct bottom starts and distinct top finishes. Their interior
positions, including any repeated visits, avoid the entire fence. -/
def ExteriorReturns [DecidableEq V] (F : AlternatingFence D r c) (W : Fin n → DirWalk D) : Prop :=
  (∀ i, (W i).start ∈ F.cols.ends ∧ (W i).finish ∈ F.cols.starts) ∧
  Function.Injective (fun i ↦ (W i).start) ∧ Function.Injective (fun i ↦ (W i).finish) ∧
  ∀ i, ∀ x ∈ (W i).verts.tail.dropLast, ¬ F.UsesVertex x

/-- Count each walk containing a vertex once, including endpoints. -/
def CongestionAtMost [DecidableEq V] (W : Fin n → DirWalk D) (b : ℕ) : Prop :=
  ∀ x : V, (Finset.univ.filter fun i : Fin n ↦ x ∈ (W i).verts).card ≤ b

end GroupOptimization.FenceClosure
