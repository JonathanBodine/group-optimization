module

public import Challenges.DeltaModularIP.Defs

/-!
# Appendix H. The directed grid theorem for intersecting brambles

A digraph is given by its directed adjacency relation. The vertices form a finite type.
Path positions and family indices start at zero. In particular, an (a,b)-fence has
`2 * a` rows and `b` columns, with row zero running to the right.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

universe u v

namespace DirectedPaths

variable {V : Type u}

/-- Appendix H.1. A loopless digraph. Opposite arcs are allowed. -/
abbrev SimpleDigraph (V : Type u) := {D : Digraph V // ∀ v, ¬ D.Adj v v}

/-- Appendix H.1. The nonempty list of vertices in a directed walk, in traversal order. -/
structure DirWalk (D : Digraph V) where
  verts : List V
  nonempty : verts ≠ []
  chain : verts.IsChain D.Adj

/-- Appendix H.1. The first vertex of the walk. -/
def DirWalk.start {D : Digraph V} (W : DirWalk D) : V := W.verts.head W.nonempty

/-- Appendix H.1. The last vertex of the walk. -/
def DirWalk.finish {D : Digraph V} (W : DirWalk D) : V := W.verts.getLast W.nonempty

/-- Appendix H.1. The walk traverses the arc xy at consecutive positions. -/
def DirWalk.HasArc {D : Digraph V} (W : DirWalk D) (x y : V) : Prop :=
  (x, y) ∈ W.verts.zip W.verts.tail

/-- Appendix H.1. Deleting X leaves the whole walk, including both ends. -/
def DirWalk.Avoids {D : Digraph V} (W : DirWalk D) (X : Finset V) : Prop :=
  ∀ v ∈ W.verts, v ∉ X

/-- Appendix H.1. A directed path repeats no vertex and may have just one vertex. -/
structure DirPath (D : Digraph V) extends DirWalk D where
  nodup : verts.Nodup

/-- Appendix H.1. The first vertex of a path. -/
abbrev DirPath.start {D : Digraph V} (P : DirPath D) : V := P.toDirWalk.start

/-- Appendix H.1. The last vertex of a path. -/
abbrev DirPath.finish {D : Digraph V} (P : DirPath D) : V := P.toDirWalk.finish

/-- Appendix H.1. A subpath is a contiguous segment in the same direction. -/
def DirPath.IsSubpath {D H : Digraph V} (P : DirPath D) (Q : DirPath H) : Prop :=
  List.IsInfix P.verts Q.verts

end DirectedPaths

open DirectedPaths

namespace FenceClosure

variable {V : Type u} {D : Digraph V}

/-- Appendix H.1. The subpath of P spanning its vertices in T, given by its vertex set.
The two outside positions witness contacts at or before and at or after the retained position. -/
def contactHull (P : DirPath D) (T : Set V) : Set V :=
  {x | ∃ a i b : Fin P.verts.length, a ≤ i ∧ i ≤ b ∧
    P.verts.get a ∈ T ∧ P.verts.get i = x ∧ P.verts.get b ∈ T}

end FenceClosure

namespace DirectedPaths

variable {V : Type u}

/-- Appendix H.1. A linkage of order r consists of r pairwise vertex-disjoint paths. -/
structure Linkage (D : Digraph V) (r : ℕ) where
  paths : Fin r → DirPath D
  disjoint : Pairwise fun i j ↦ (paths i).verts.Disjoint (paths j).verts

namespace Linkage

variable {D : Digraph V} {r : ℕ}

/-- Appendix H.1. The start set of the linkage. -/
def starts [DecidableEq V] (U : Linkage D r) : Finset V :=
  Finset.univ.image fun i ↦ (U.paths i).start

/-- Appendix H.1. The end set of the linkage. -/
def ends [DecidableEq V] (U : Linkage D r) : Finset V :=
  Finset.univ.image fun i ↦ (U.paths i).finish

/-- Appendix H.1. A vertex in the union of the paths. -/
def UsesVertex (U : Linkage D r) (x : V) : Prop := ∃ i, x ∈ (U.paths i).verts

/-- Appendix H.1. The arcs in the union of the paths, on the ambient vertex type. -/
def arcGraph (U : Linkage D r) : Digraph V where
  Adj x y := ∃ i, (U.paths i).toDirWalk.HasArc x y

end Linkage

end DirectedPaths

namespace FenceClosure

variable {V : Type u} {D : Digraph V} {n : ℕ}

/-- Appendix H.1. At most b walks visit any vertex, counting each walk only once. -/
def CongestionAtMost [DecidableEq V] (W : Fin n → DirWalk D) (b : ℕ) : Prop :=
  ∀ x : V, (Finset.univ.filter fun i : Fin n ↦ x ∈ (W i).verts).card ≤ b

end FenceClosure

namespace DirectedPaths

variable {V : Type u}

/-- Appendix H.1. Every two equally large subsets of a well-linked set can be linked
in the specified direction by that many paths. The subsets may overlap. -/
def WellLinked [DecidableEq V] (D : Digraph V) (A : Finset V) : Prop :=
  ∀ S T : Finset V, S ⊆ A → T ⊆ A → S.card = T.card →
    ∃ U : Linkage D S.card, U.starts = S ∧ U.ends = T

/-- Appendix H.1. The heads from A and the tails to A are separate linkages.
They may meet one another and Q. -/
def AnchoredAt [DecidableEq V] {D : Digraph V} {q : ℕ} (Q : Linkage D q) (A : Finset V) : Prop :=
  (∃ L : Linkage D q, L.starts ⊆ A ∧ L.ends = Q.starts) ∧
  (∃ L : Linkage D q, L.starts = Q.ends ∧ L.ends ⊆ A)

/-- Appendix H.1. Delete just the arc uv. -/
def deleteArc (D : Digraph V) (u v : V) : Digraph V where
  Adj x y := D.Adj x y ∧ (x, y) ≠ (u, v)

/-- Appendix H.1. For a linkage of positive order, deleting any of its arcs outside H
destroys every full linkage between its start and end sets in the union with H.
Omitted vertices of H may be left isolated. -/
def RelMinimal [DecidableEq V] {D : Digraph V} {r : ℕ} (U : Linkage D r)
    (H : Digraph V) : Prop :=
  ∀ u v, U.arcGraph.Adj u v → ¬ H.Adj u v →
    ¬ ∃ L : Linkage (deleteArc (H ⊔ U.arcGraph) u v) r, L.starts = U.starts ∧ L.ends = U.ends

end DirectedPaths

namespace BrambleWall

variable {V : Type u}

/-- Appendix H.1. A nonempty vertex set is strongly connected when every ordered pair
is joined by a path inside it. -/
def SimpleIsStronglyConnectedSet (D : Digraph V) (B : Finset V) : Prop :=
  B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, ∃ P : DirPath D,
    P.start = x ∧ P.finish = y ∧ ∀ w ∈ P.verts, w ∈ B

/-- Appendix H.1. The strong members intersect pairwise. Taking the subgraph induced
by each member's vertices preserves strong connectivity, intersections and hitting sets. -/
def SimpleIsIntersectingBramble [DecidableEq V] (D : Digraph V) (ℬ : Finset (Finset V)) : Prop :=
  (∀ B ∈ ℬ, SimpleIsStronglyConnectedSet D B) ∧
  ∀ B ∈ ℬ, ∀ C ∈ ℬ, (B ∩ C).Nonempty

/-- Appendix H.1. The bramble has order at least T if every hitting set has size ≥ T. -/
def SimpleHittingNumberGe [DecidableEq V] (ℬ : Finset (Finset V)) (T : ℕ) : Prop :=
  ∀ X : Finset V, (∀ B ∈ ℬ, (B ∩ X).Nonempty) → T ≤ X.card

end BrambleWall

namespace FenceClosure

variable {V : Type u} {D : Digraph V} {r c : ℕ}

/-- Appendix H.1. All contacts with A precede all contacts with B along P. -/
def PrecedesOn (P A B : DirPath D) : Prop :=
  ∀ i j : Fin P.verts.length, P.verts.get i ∈ A.verts → P.verts.get j ∈ B.verts → i < j

/-- Appendix H.1. An alternating fence with r rows and c columns. For r = 2a with
a ≥ 1, each column meets the disjoint rows in order. Even indices (odd row numbers)
meet the columns in increasing order, odd indices in decreasing order. Tops and bottoms
are distinct since each column meets at least two rows and the columns are disjoint. -/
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

/-- Appendix H.1. The vertices of the rows and columns together. -/
def AlternatingFence.UsesVertex (F : AlternatingFence D r c) (x : V) : Prop :=
  F.rows.UsesVertex x ∨ F.cols.UsesVertex x

/-- Appendix H.1. The arcs of the rows and columns together. -/
def AlternatingFence.arcGraph (F : AlternatingFence D r c) : Digraph V :=
  F.rows.arcGraph ⊔ F.cols.arcGraph

/-- Appendix H.1. The t rings run cyclically through 2t positions. Even spokes point
to the next ring, odd spokes to the preceding ring. -/
def CylindricalGrid (t : ℕ) : Digraph (Fin t × Fin (2 * t)) where
  Adj x y :=
    (x.1 = y.1 ∧ y.2.val = (x.2.val + 1) % (2 * t)) ∨
    (x.2 = y.2 ∧ ((x.2.val % 2 = 0 ∧ x.1.val + 1 = y.1.val) ∨
                   (x.2.val % 2 = 1 ∧ y.1.val + 1 = x.1.val)))

end FenceClosure

open FenceClosure

namespace LinkageWall

/-- Appendix H.1. An interior crossing splits into halves 0 and 1. A boundary crossing
keeps just the single vertex 0. -/
def lastHalf {q : ℕ} (row : Fin q) : ℕ :=
  if 0 < row.val ∧ row.val + 1 < q then 1 else 0

/-- Appendix H.1. A wall vertex is a grid crossing paired with its half index. -/
abbrev WallVert (q : ℕ) :=
  (c : Fin q × Fin (2 * q)) × Fin (lastHalf c.1 + 1)

/-- Appendix H.1. The vertex receiving the arcs into a crossing. -/
def inNail {q : ℕ} (c : Fin q × Fin (2 * q)) : WallVert q :=
  ⟨c, 0⟩

/-- Appendix H.1. The vertex sending the arcs out of a crossing. -/
def outNail {q : ℕ} (c : Fin q × Fin (2 * q)) : WallVert q :=
  ⟨c, Fin.last (lastHalf c.1)⟩

/-- Appendix H.1. The elementary cylindrical wall of order q, with an arc between
the two halves of each interior crossing and the original grid arcs reattached. -/
def CylindricalWall (q : ℕ) : Digraph (WallVert q) where
  Adj x y :=
    (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨
    ((CylindricalGrid q).Adj x.1 y.1 ∧ x = outNail x.1 ∧ y = inNail y.1)

/-- Appendix H.1. A subdivision of H in D has distinct branch vertices and replaces
each arc by a positive-length path. The interiors are disjoint and avoid all branches. -/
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

/-- Appendix H.1. A subdivision of the elementary cylindrical wall of order q. -/
abbrev WallSubdivision {V : Type v} (D : Digraph V) (q : ℕ) :=
  Subdivision (CylindricalWall q) D

end LinkageWall

namespace FenceClosure

variable {V : Type u}

/-- Appendix H.1. An arc is butterfly contractible if it is the only arc leaving its
tail or the only arc entering its head. -/
structure ButterflyStep (G : Digraph V) where
  tail : V
  head : V
  distinct : tail ≠ head
  arc : G.Adj tail head
  degree : (∀ w, G.Adj tail w → w = head) ∨ (∀ w, G.Adj w head → w = tail)

/-- Appendix H.1. Identify the tail with the head, delete loops and merge parallel arcs. -/
def ButterflyStep.contract {G : Digraph V} (b : ButterflyStep G) :
    Digraph {w : V // w ≠ b.tail} where
  Adj x y := x ≠ y ∧ (G.Adj x.val y.val ∨
    (x.val = b.head ∧ G.Adj b.tail y.val) ∨ (y.val = b.head ∧ G.Adj x.val b.tail))

/-- Appendix H.1. A sequence of butterfly contractions ending in a copy of H.
The final bijection preserves adjacency in both directions. -/
inductive ButterflyContractsTo {W : Type v} (H : Digraph W) : {U : Type u} → Digraph U → Prop where
  | iso {U : Type u} {G : Digraph U} (e : G.Adj ≃r H.Adj) : ButterflyContractsTo H G
  | step {U : Type u} {G : Digraph U} (b : ButterflyStep G)
      (rest : ButterflyContractsTo H b.contract) : ButterflyContractsTo H G

/-- Appendix H.1. A subgraph of D contracts to H. Choose its vertices and then its arcs. -/
def HasButterflyMinor {W : Type v} (D : Digraph V) (H : Digraph W) : Prop :=
  ∃ (S : Set V) (G : SimpleDigraph S), (∀ x y : S, G.val.Adj x y → D.Adj x.val y.val) ∧
    ButterflyContractsTo H G.val

end FenceClosure

namespace DirectedPaths

variable {V : Type u}

/-- Lemma H.1. A walk from s to t in the digraph obtained by deleting X. -/
def WalkAvoiding (D : Digraph V) (s t : V) (X : Finset V) : Prop :=
  ∃ W : DirWalk D, W.start = s ∧ W.finish = t ∧ W.Avoids X

/-- Lemma H.2(iii). On any path of H avoiding X, once the value is at most a,
it stays at most a until the end. -/
def SublevelIsSuffix (H : Digraph V) (d : V → ℤ) (a : ℤ) (X : Finset V) : Prop :=
  ∀ P : DirPath H, P.toDirWalk.Avoids X → ∀ i j : Fin P.verts.length, i ≤ j →
    d (P.verts.get i) ≤ a → d (P.verts.get j) ≤ a

end DirectedPaths

namespace FenceTraversals

variable {V : Type u} {D : Digraph V} {k w : ℕ}

/-- Lemma H.3. Every traversal meets every longitudinal path. Along each such path
the contacts occur in traversal order. Since each meeting is nonempty, the consecutive
comparisons of the lemma give precisely the same order on all pairs. -/
def OrderedTraversals (L : Linkage D k) (C : Linkage D w) : Prop :=
  (∀ j i, ∃ x ∈ (L.paths j).verts, x ∈ (C.paths i).verts) ∧
  ∀ j i i', i < i' → PrecedesOn (L.paths j) (C.paths i) (C.paths i')

/-- Lemma H.3. Each path of H is its longitudinal path cropped from its first
to its last contact with the traversals. -/
def IsContactHullFamily (L : Linkage D k) (C : Linkage D w) (H : Linkage D k) : Prop :=
  ∀ j, (H.paths j).IsSubpath (L.paths j) ∧
    ∀ x, x ∈ (H.paths j).verts ↔ x ∈ contactHull (L.paths j) {v | C.UsesVertex v}

end FenceTraversals

namespace FenceClosure

variable {V : Type u} {D : Digraph V} {r c n : ℕ}

/-- Lemmas H.4–H.6. The union of the fence and the returns, on exactly the vertices
they visit and with exactly the arcs they traverse. -/
def AlternatingFence.withReturns (F : AlternatingFence D r c) (W : Fin n → DirWalk D) :
    Digraph {x : V // F.UsesVertex x ∨ ∃ i, x ∈ (W i).verts} where
  Adj x y := F.arcGraph.Adj x.val y.val ∨ ∃ i, (W i).HasArc x.val y.val

/-- Lemma H.4(i). The walks go from distinct bottoms to distinct tops.
Every interior position avoids the fence, so each endpoint occurs only once. -/
def ExteriorReturns [DecidableEq V] (F : AlternatingFence D r c) (W : Fin n → DirWalk D) : Prop :=
  (∀ i, (W i).start ∈ F.cols.ends ∧ (W i).finish ∈ F.cols.starts) ∧
  Function.Injective (fun i ↦ (W i).start) ∧ Function.Injective (fun i ↦ (W i).finish) ∧
  ∀ i, ∀ x ∈ (W i).verts.tail.dropLast, ¬ F.UsesVertex x

end FenceClosure

namespace OrderedReturns

variable {V : Type v} {D : Digraph V} {n : ℕ}

/-- Lemma H.5. The n starts are the last n bottoms and the n ends are the first n
tops. Column j in the paper has index j − 1. -/
def FullReturn [DecidableEq V] (F : AlternatingFence D (6 * n) (3 * n)) (R : Linkage D n) : Prop :=
  R.starts = (Finset.univ.filter fun j : Fin (3 * n) ↦ 2 * n ≤ j.val).image
      (fun j ↦ (F.cols.paths j).finish) ∧
  R.ends = (Finset.univ.filter fun j : Fin (3 * n) ↦ j.val < n).image
      (fun j ↦ (F.cols.paths j).start)

end OrderedReturns

namespace OuterReturns

/-- Lemma H.6. Starts lie among the last ⌊c/3⌋ bottoms and ends among the first
⌊c/3⌋ tops. Internal meetings with the fence are unrestricted. -/
def OuterThirdReturns {V : Type u} {D : Digraph V} {a c r : ℕ}
    (F : AlternatingFence D a c) (R : Linkage D r) : Prop :=
  let h := c / 3
  ∀ i : Fin r,
    (∃ j : Fin c, c - h ≤ j.val ∧ (R.paths i).start = (F.cols.paths j).finish) ∧
    (∃ j : Fin c, j.val < h ∧ (R.paths i).finish = (F.cols.paths j).start)

end OuterReturns

namespace LinkageWall

/-- Lemmas H.8 and H.9. Some z paths of P all meet each of at least n paths of Q.
Both sets of paths are selected before testing the intersections. -/
def CommonContacts {V : Type u} {D : Digraph V} {p r : ℕ}
    (P : Linkage D p) (Q : Linkage D r) (z n : ℕ) : Prop :=
  ∃ (I : Finset (Fin p)) (J : Finset (Fin r)), I.card = z ∧ n ≤ J.card ∧
    ∀ i ∈ I, ∀ j ∈ J, ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts

end LinkageWall

end GroupOptimization
