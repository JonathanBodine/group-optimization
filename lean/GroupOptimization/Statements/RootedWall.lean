module

public import GroupOptimization.Statements.BrambleWall

@[expose] public section

namespace GroupOptimization.RootedWall

open GroupOptimization.DirectedPaths GroupOptimization.LinkageWall
open scoped Classical

universe u

variable {V : Type u}

/-- The ordered sides cover the graph, with no arc from the strict first side
to the strict second side. Swapping the sides tests the other orientation. -/
def DirectedSeparation [Fintype V] [DecidableEq V] (D : Digraph V)
    (A B : Finset V) : Prop :=
  A ∪ B = Finset.univ ∧ ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ D.Adj x y

/-- A whole SCC of `D - X`, represented on the original vertex type. Both
walks avoid `X` at every position, including their endpoints. -/
def IsSCCAfter (D : Digraph V) (X C : Finset V) : Prop :=
  ∃ v : V, v ∉ X ∧ ∀ w : V, w ∈ C ↔ WalkAvoiding D v w X ∧ WalkAvoiding D w v X

/-- Quotient vertices are the parts themselves. An original arc in the given
direction between distinct parts gives one quotient arc. -/
def quotientDigraph (D : Digraph V) (P : Finset (Finset V)) : SimpleDigraph P :=
  ⟨⟨fun B C ↦ B ≠ C ∧ ∃ x ∈ B.val, ∃ y ∈ C.val, D.Adj x y⟩, fun _ h ↦ h.1 rfl⟩

/-- The quotient deletion removes every part containing an original deletion. -/
noncomputable def hitParts (P : Finset (Finset V)) (X : Finset V) : Finset P :=
  Finset.univ.filter fun B : P ↦ ∃ x ∈ B.val, x ∈ X

/-- Original vertices in the union of the indicated quotient vertices. -/
def partUnion [DecidableEq V] {P : Finset (Finset V)} (C : Finset P) : Finset V :=
  C.biUnion Subtype.val

/-- One merge, witnessed by `X`. Replace all parts of one surviving SCC
outside `Q X` by their union. The SCC has at least two parts. -/
def MergeStep [DecidableEq V] (D : Digraph V) (Q : Finset V → Finset V) (s : ℕ)
    (P P' : Finset (Finset V)) : Prop :=
  ∃ (X : Finset V) (C : Finset P), X.card < s ∧
    IsSCCAfter (quotientDigraph D P).val (hitParts P X) C ∧ 2 ≤ C.card ∧
    Disjoint (partUnion C) (Q X) ∧ P' = insert (partUnion C) (P \ C.image Subtype.val)

/-- A finite sequence of merges starts with the singleton partition. Each
final part is strong, and each nonsingleton has a small witness disjoint
from it for which it misses the majority component. At termination every
surviving SCC of at least two parts expands entirely into `Q X`. -/
def FinalQuotient [Fintype V] [DecidableEq V] (D : Digraph V) (Q : Finset V → Finset V)
    (s : ℕ) (P : Finset (Finset V)) : Prop :=
  Relation.ReflTransGen (MergeStep D Q s) (Finset.univ.image fun v : V ↦ {v}) P ∧
  (∀ v : V, ∃! B : P, v ∈ B.val) ∧
  (∀ B : P, BrambleWall.SimpleIsStronglyConnectedSet D B.val ∧
    (1 < B.val.card → ∃ X : Finset V, X.card < s ∧ Disjoint B.val X ∧ Disjoint B.val (Q X))) ∧
  ∀ (X : Finset V) (C : Finset P), X.card < s →
    IsSCCAfter (quotientDigraph D P).val (hitParts P X) C → 2 ≤ C.card → partUnion C ⊆ Q X

/-- All vertices traversed by the subdivided ring in row `i`, including the
split paths, the clockwise gaps and the gap across column zero. Inter-ring
spoke gaps have their endpoints in different rows. -/
def ringVertices {D : Digraph V} {q : ℕ} (W : WallSubdivision D q) (i : Fin q) : Set V :=
  {v | ∃ (x y : WallVert q) (e : (CylindricalWall q).Adj x y),
    x.1.1 = i ∧ y.1.1 = i ∧ v ∈ (W.arcPath e).verts}

/-- Shortest paths from a common root to every vertex. Prefix consistency
makes these paths a single out-tree. Each prescribed arc is in that tree. -/
def ShortestTreeContains (G : Digraph V) (used : V → V → Prop) : Prop :=
  ∃ (root : V) (path : V → DirPath G),
    (∀ v, (path v).start = root ∧ (path v).finish = v ∧
      ∀ R : DirPath G, R.start = root → R.finish = v → (path v).verts.length ≤ R.verts.length) ∧
    (∀ v w, v ∈ (path w).verts → (path v).verts.IsPrefix (path w).verts) ∧
    ∀ x y, used x y → (path y).toDirWalk.HasArc x y

/-- Internal wall arcs of a part are routed in a shortest-path tree of its
induced graph, directed from or toward the root. Coincident attachments can
use the same vertex and require no intervening arc. -/
def TreeRoutingInPart {D : Digraph V} {q : ℕ} (W : WallSubdivision D q)
    (B : Finset V) : Prop :=
  let G : Digraph B := ⟨fun x y ↦ D.Adj x.val y.val⟩
  let used (x y : B) := ∃ (c d : WallVert q) (e : (CylindricalWall q).Adj c d),
    (W.arcPath e).toDirWalk.HasArc x.val y.val
  (∃ x y, used x y) →
    ShortestTreeContains G used ∨ ShortestTreeContains ⟨fun x y ↦ G.Adj y x⟩ (fun x y ↦ used y x)

/-- Each lifted branch vertex lies in the corresponding quotient part.
Reading the parts along each lifted arc path and suppressing consecutive
equal parts gives exactly its quotient arc path, in order. -/
def IsWallLift [DecidableEq V] {D : Digraph V} {q : ℕ} {P : Finset (Finset V)}
    (U : WallSubdivision (quotientDigraph D P).val q) (W : WallSubdivision D q) : Prop :=
  ∃ partOf : V → P, (∀ v B, partOf v = B ↔ v ∈ B.val) ∧
    (∀ c, partOf (W.branch c) = U.branch c) ∧
    (∀ (c d : WallVert q) (e : (CylindricalWall q).Adj c d),
      ((W.arcPath e).verts.map partOf).destutter (· ≠ ·) = (U.arcPath e).verts) ∧
    ∀ B : P, TreeRoutingInPart W B.val

/-- Any selection of more than `|X|` whole rings contains one in `Q X`.
In particular the caller may discard the two extreme rings, keep consecutive
interior rings, and retain the first twice-as-many spokes. Such a square
subwall keeps each selected ring whole, including the clockwise wraparound. -/
def SurvivingRing {D : Digraph V} {q : ℕ} (W : WallSubdivision D q)
    (Q : Finset V → Finset V) (s : ℕ) : Prop :=
  ∀ X : Finset V, X.card < s → ∀ I : Finset (Fin q), X.card < I.card →
    ∃ i ∈ I, ringVertices W i ⊆ (Q X : Set V)

end GroupOptimization.RootedWall
