module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Infix
public import Mathlib.Logic.Relation
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs

@[expose] public section

namespace GroupOptimization.DirectedPaths

universe u

variable {V : Type u}

/-- A directed adjacency relation with no loops. Both orientations of a pair may be present. -/
abbrev SimpleDigraph (V : Type u) := {D : Digraph V // ∀ v, ¬ D.Adj v v}

/-- A walk lists its vertices in traversal order. Only successive vertices must be adjacent. -/
structure DirWalk (D : Digraph V) where
  verts : List V
  nonempty : verts ≠ []
  chain : verts.IsChain D.Adj

def DirWalk.start {D : Digraph V} (W : DirWalk D) : V := W.verts.head W.nonempty

def DirWalk.finish {D : Digraph V} (W : DirWalk D) : V := W.verts.getLast W.nonempty

/-- An arc of the walk is a consecutive pair in the indicated direction. -/
def DirWalk.HasArc {D : Digraph V} (W : DirWalk D) (x y : V) : Prop :=
  (x, y) ∈ W.verts.zip W.verts.tail

/-- Vertex deletions apply to every position, including both ends. -/
def DirWalk.Avoids {D : Digraph V} (W : DirWalk D) (X : Finset V) : Prop :=
  ∀ v ∈ W.verts, v ∉ X

/-- A directed path is a walk with distinct vertices. -/
structure DirPath (D : Digraph V) extends DirWalk D where
  nodup : verts.Nodup

abbrev DirPath.start {D : Digraph V} (P : DirPath D) : V := P.toDirWalk.start

abbrev DirPath.finish {D : Digraph V} (P : DirPath D) : V := P.toDirWalk.finish

/-- The vertices of `P` form one contiguous segment of `Q`, in the same direction and
including both ends of the segment. The paths may be presented in different subgraphs. -/
def DirPath.IsSubpath {D H : Digraph V} (P : DirPath D) (Q : DirPath H) : Prop :=
  List.IsInfix P.verts Q.verts

/-- A linkage of order `r` has `r` pairwise vertex-disjoint paths, including their ends. -/
structure Linkage (D : Digraph V) (r : ℕ) where
  paths : Fin r → DirPath D
  disjoint : Pairwise fun i j ↦ (paths i).verts.Disjoint (paths j).verts

namespace Linkage

variable {D : Digraph V} {r : ℕ}

def starts [DecidableEq V] (U : Linkage D r) : Finset V :=
  Finset.univ.image fun i ↦ (U.paths i).start

def ends [DecidableEq V] (U : Linkage D r) : Finset V :=
  Finset.univ.image fun i ↦ (U.paths i).finish

def UsesVertex (U : Linkage D r) (x : V) : Prop := ∃ i, x ∈ (U.paths i).verts

/-- The spanning digraph whose arcs are exactly the arcs traversed by linkage members. -/
def arcGraph (U : Linkage D r) : Digraph V where
  Adj x y := ∃ i, (U.paths i).toDirWalk.HasArc x y

end Linkage

/-- Every ordered pair of equally large subsets of `A` is linked in the ambient digraph.
The two subsets may overlap. -/
def WellLinked [DecidableEq V] (D : Digraph V) (A : Finset V) : Prop :=
  ∀ S T : Finset V, S ⊆ A → T ⊆ A → S.card = T.card →
    ∃ U : Linkage D S.card, U.starts = S ∧ U.ends = T

/-- The heads from `A` and the tails to `A` are two separate linkages. -/
def AnchoredAt [DecidableEq V] {D : Digraph V} {q : ℕ} (Q : Linkage D q) (A : Finset V) : Prop :=
  (∃ L : Linkage D q, L.starts ⊆ A ∧ L.ends = Q.starts) ∧
  (∃ L : Linkage D q, L.starts = Q.ends ∧ L.ends ⊆ A)

/-- Delete a single oriented arc, retaining the vertex type. -/
def deleteArc (D : Digraph V) (u v : V) : Digraph V where
  Adj x y := D.Adj x y ∧ (x, y) ≠ (u, v)

/-- Relative minimality with respect to the available arcs of `H`. Deleting any used arc
outside `H` from the arc union destroys all linkages of full order between the actual endpoint
sets of `U`. For minimality relative to a linkage `Q`, take `H = Q.arcGraph`. -/
def RelMinimal [DecidableEq V] {D : Digraph V} {r : ℕ} (U : Linkage D r)
    (H : Digraph V) : Prop :=
  ∀ u v, U.arcGraph.Adj u v → ¬ H.Adj u v →
    ¬ ∃ L : Linkage (deleteArc (H ⊔ U.arcGraph) u v) r, L.starts = U.starts ∧ L.ends = U.ends

/-- The strong component of `v` consists of the vertices mutually reachable with `v`.
Reflexive transitive closure includes walks of length zero. -/
def scc (D : Digraph V) (v : V) : Set V :=
  {w | Relation.ReflTransGen D.Adj v w ∧ Relation.ReflTransGen D.Adj w v}

/-- A topological order in the sink-first convention. Equal labels mean precisely membership
in the same SCC. Labels strictly decrease along arcs between different components. -/
def IsSCCOrder (D : Digraph V) (b : V → ℤ) : Prop :=
  (∀ v w, b v = b w ↔ w ∈ scc D v) ∧ (∀ v w, D.Adj v w → b w ≤ b v)

/-- A walk from `s` to `t` survives deletion of all vertices of `X`. -/
def WalkAvoiding (D : Digraph V) (s t : V) (X : Finset V) : Prop :=
  ∃ W : DirWalk D, W.start = s ∧ W.finish = t ∧ W.Avoids X

/-- Directed vertex Menger for two distinct nonadjacent terminals. The deleted vertices exclude
the terminals. Only the terminals may be shared by different paths. -/
def TerminalMenger (D : Digraph V) : Prop :=
  ∀ (s t : V) (k : ℕ), s ≠ t → ¬ D.Adj s t → ¬ D.Adj t s →
    ((∃ P : Fin k → DirPath D, Function.Injective P ∧
      (∀ i, (P i).start = s ∧ (P i).finish = t) ∧
      Pairwise fun i j ↦ ∀ v ∈ (P i).verts, v ∈ (P j).verts → v = s ∨ v = t) ↔
    ∀ X : Finset V, X.card < k → s ∉ X → t ∉ X → WalkAvoiding D s t X)

/-- Directed vertex Menger for arbitrary, possibly overlapping terminal sets. Deletions may hit
either set. A surviving vertex of their intersection itself gives a surviving walk. -/
def SetMenger [DecidableEq V] (D : Digraph V) : Prop :=
  ∀ (S T : Finset V) (k : ℕ),
    (∃ U : Linkage D k, U.starts ⊆ S ∧ U.ends ⊆ T) ↔
    ∀ X : Finset V, X.card < k → ∃ s ∈ S, ∃ t ∈ T, WalkAvoiding D s t X

/-- Residual digraph of the unit flow along each member of `U`, with fixed supplies at its starts
and demands at its ends. Write `inl v = v⁻` and `inr v = v⁺`. Every vertex arc `v⁻ → v⁺`
has capacity one. In `H ⊔ U.arcGraph` each arc `u⁺ → v⁻` has capacity two on `H` and one
elsewhere. The cases list the forward arcs with spare capacity and the reverses with positive
flow. A singleton member sends one unit through its vertex arc. -/
def residualDigraph {D : Digraph V} {r : ℕ} (U : Linkage D r) (H : Digraph V) :
    Digraph (V ⊕ V) where
  Adj
    | .inl u, .inr v => (u = v ∧ ¬ U.UsesVertex u) ∨ U.arcGraph.Adj v u
    | .inr u, .inl v => (u = v ∧ U.UsesVertex u) ∨ H.Adj u v
    | _, _ => False

/-- For the SCC labels of the residual digraph associated to `H`, the time `d_H(v)` at an
original vertex is the label of its outgoing half. -/
def residualTime (b : V ⊕ V → ℤ) (v : V) : ℤ := b (.inr v)

/-- The exceptional set `X_a` consists of the vertex arcs straddling the integer cutoff `a`.
The lower inequality is inclusive and the upper inequality is strict. -/
def residualCut [Fintype V] (b : V ⊕ V → ℤ) (a : ℤ) : Finset V :=
  Finset.univ.filter fun v ↦ b (.inl v) ≤ a ∧ a < residualTime b v

/-- On every directed path of `H` avoiding `X`, the vertices of time at most `a` form a
suffix, possibly empty or the whole path. Positions `i ≤ j` are in traversal order. -/
def SublevelIsSuffix (H : Digraph V) (d : V → ℤ) (a : ℤ) (X : Finset V) : Prop :=
  ∀ P : DirPath H, P.toDirWalk.Avoids X → ∀ i j : Fin P.verts.length, i ≤ j →
    d (P.verts.get i) ≤ a → d (P.verts.get j) ≤ a

/-- A single residual SCC order works at every cutoff. Time is nondecreasing on a linkage
member and strictly increases on its arcs outside `H`. Each exceptional vertex is used,
and each member contributes at most one such vertex at each cutoff. -/
def ResidualOrdering [Fintype V] [DecidableEq V] (D : Digraph V) : Prop :=
  ∀ (r : ℕ) (U : Linkage D r) (H : Digraph V), H ≤ D → RelMinimal U H →
    ∃ b : V ⊕ V → ℤ, IsSCCOrder (residualDigraph U H) b ∧
      (∀ u v, U.arcGraph.Adj u v →
        b (.inl u) ≤ residualTime b u ∧ residualTime b u ≤ b (.inl v) ∧
        b (.inl v) ≤ residualTime b v ∧ (¬ H.Adj u v → residualTime b u < b (.inl v))) ∧
      ∀ a : ℤ, let X := residualCut b a
        X.card ≤ r ∧ (∀ v ∈ X, U.UsesVertex v) ∧
        (∀ i, ((U.paths i).verts.toFinset ∩ X).card ≤ 1) ∧
        SublevelIsSuffix H (residualTime b) a X

/-- For a positive number `c` of colors and target size `h`, there is a threshold valid for
every larger ground set and every coloring. The unordered pair of distinct indices is supplied
to the coloring in its unique increasing order `i < j`. -/
def PairRamsey : Prop :=
  ∀ c h : ℕ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ color : (i j : Fin n) → i < j → Fin c,
      ∃ S : Finset (Fin n), S.card = h ∧
        ∃ k : Fin c, ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i < j, color i j hij = k

/-- Among more than `p * q` distinct ordered values there is a strictly increasing subsequence
of at least `p + 1` terms or a strictly decreasing one of at least `q + 1` terms. Subsets
of positions carry the original order on `Fin n`. -/
def ErdosSzekeres : Prop :=
  ∀ (α : Type u) [LinearOrder α] (n p q : ℕ) (f : Fin n → α), Function.Injective f →
    p * q < n →
      (∃ S : Finset (Fin n), p < S.card ∧ StrictMonoOn f S) ∨
      (∃ S : Finset (Fin n), q < S.card ∧ StrictAntiOn f S)

/-- Among more than `p * q` indexed, nonempty, closed integer intervals there are `p + 1`
pairwise disjoint ones or a point common to `q + 1` of them. Endpoints are included and equal
intervals with different indices count as different members of the family. -/
def IntervalDichotomy : Prop :=
  ∀ (n p q : ℕ) (lo hi : Fin n → ℤ), (∀ i, lo i ≤ hi i) → p * q < n →
    (∃ S : Finset (Fin n), p < S.card ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Disjoint (Set.Icc (lo i) (hi i)) (Set.Icc (lo j) (hi j))) ∨
    (∃ x : ℤ, q < (Finset.univ.filter fun i ↦ lo i ≤ x ∧ x ≤ hi i).card)

/-- DirectedPaths, the joint finite digraph and selection toolkit. Both Menger criteria and the residual
ordering concern the given finite loopless digraph, including the empty digraph. -/
def Statement : Prop :=
  (∀ (V : Type u) [Fintype V] [DecidableEq V] (D : SimpleDigraph V),
    (∃ b, IsSCCOrder D.val b) ∧ TerminalMenger D.val ∧ SetMenger D.val ∧ ResidualOrdering D.val) ∧
  PairRamsey ∧ ErdosSzekeres.{u} ∧ IntervalDichotomy

end GroupOptimization.DirectedPaths
