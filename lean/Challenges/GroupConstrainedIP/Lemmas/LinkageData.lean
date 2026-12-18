module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer
public import Challenges.GroupConstrainedIP.GainGraphs

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GainGraphs

open scoped Classical

variable {V E G : Type*} {D : GainMultidigraph V E G}

/-- A linkage with cycles in Theorem 7.1. All paths and cycles are mutually disjoint. Order zero
leaves a cycle packing. -/
structure PathCycleFamily (D : GainMultidigraph V E G) (k : ℕ) where
  linkage : ArcLinkage D k
  packing : CyclePacking D
  disjoint : ∀ i, ∀ C ∈ packing.cycles, ∀ u ∈ (linkage.path i).toWalk.verts, u ∉ C.verts

/-- Sum of all path and cycle gains in Theorem 7.1. -/
def PathCycleFamily.totalGain [AddCommGroup G] {k : ℕ} (F : PathCycleFamily D k) : G :=
  (∑ i, (F.linkage.path i).toWalk.gain) + F.packing.totalGain

end GainGraphs

namespace Wall

open GainGraphs
open scoped Classical

variable {G V E : Type*} [AddCommGroup G] [Fintype G]

/-- Theorem 7.1 assumes a gain ρ missing from all linkages with cycles using at most d − 1 paths.
-/
def Missing (D : GainMultidigraph V E G) (A B : Finset V) (ρ : G) : Prop :=
  ∀ k ≤ Fintype.card G - 1, ∀ F : PathCycleFamily D k,
    F.linkage.starts ⊆ A → F.linkage.ends ⊆ B → F.totalGain ≠ ρ

end Wall

open GainGraphs

namespace BrambleWall

variable {V E : Type} (D : GainMultidigraph V E Unit)

/-- Theorem 7.2. Each nonempty bramble member connects every ordered pair internally.
A one-vertex path suffices for equal endpoints. -/
def IsStronglyConnectedSet (B : Finset V) : Prop :=
  B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, ∃ P : ArcPath D,
    P.start = x ∧ P.finish = y ∧ ∀ w ∈ P.toWalk.verts, w ∈ B

/-- Theorem 7.2 requires pairwise intersecting strong subgraphs. Taking induced
subgraphs on their vertex sets preserves all the required paths. -/
def IsIntersectingBramble [DecidableEq V] (ℬ : Finset (Finset V)) : Prop :=
  (∀ B ∈ ℬ, IsStronglyConnectedSet D B) ∧ ∀ B ∈ ℬ, ∀ C ∈ ℬ, (B ∩ C).Nonempty

/-- The order in Theorem 7.2 is at least t if every hitting set has size at least t. -/
def HittingNumberGe [DecidableEq V] (ℬ : Finset (Finset V)) (t : ℕ) : Prop :=
  ∀ X : Finset V, (∀ B ∈ ℬ, (B ∩ X).Nonempty) → t ≤ X.card

end BrambleWall

namespace GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open GainGraphs

variable {V E G : Type} {D : GainMultidigraph V E G} {w l r : ℕ}

/-- Subgraph in Lemma C.1 and Claim C.B. Store allowed vertices and arcs separately
so that linkages stay in the specified union, which may include isolated vertices. -/
structure Region (V E : Type) where
  nodes : Set V
  edges : Set E

/-- Section 7.2 and Claim C.B. Both ends of every arc belong to the subgraph. -/
def Region.Subgraph (F : Region V E) (D : GainMultidigraph V E G) :=
  ∀ a ∈ F.edges, D.tail a ∈ F.nodes ∧ D.head a ∈ F.nodes

/-- Section 7.2 and Lemma C.1. The ambient graph. -/
def whole (V E : Type) : Region V E := ⟨Set.univ, Set.univ⟩

/-- Section 7.2. The union of two subgraphs. -/
def Region.join (F H : Region V E) : Region V E := ⟨F.nodes ∪ H.nodes, F.edges ∪ H.edges⟩

/-- Section 7.2 and Lemma C.1. Inclusion of subgraphs. -/
def Region.inside (F H : Region V E) := F.nodes ⊆ H.nodes ∧ F.edges ⊆ H.edges

/-- Lemma C.1. Record the vertices and arcs used by a linkage in the union. -/
def track (L : ArcLinkage D r) : Region V E :=
  ⟨{v | L.UsesVertex v}, {a | ∃ i, a ∈ (L.path i).arcs}⟩

/-- Section 7.2. A cluster admits all equal-size subset linkages internally. Theorem 7.2 uses
ambient vertex sets. A restricted union in Lemma C.1 or a switched interval in Lemma 7.4
also specifies which arcs can be used. -/
structure Cluster (D : GainMultidigraph V E G) (w : ℕ) where
  part : Region V E
  I : Finset V
  O : Finset V
  size : I.card = w ∧ O.card = w
  apart : Disjoint I O
  valid : part.Subgraph D
  link : ∀ A B : Finset V, A ⊆ I → B ⊆ O → A.card = B.card →
    ∃ L : ArcLinkage D A.card, L.starts = A ∧ L.ends = B ∧ (track L).inside part

/-- Definition before Lemma C.1. The linkage at i joins cluster i to its successor.
The rotation finRotate l sends the last index back to the first. That linkage
is present for a cycle and absent for a path. -/
structure Chain (D : GainMultidigraph V E G) (w l : ℕ) (cyclic : Bool) where
  pos : 0 < l
  cluster : Fin l → Cluster D w
  apart : Pairwise fun i j ↦ Disjoint (cluster i).part.nodes (cluster j).part.nodes
  join : Fin l → Option (ArcLinkage D w)
  existsJoin : ∀ i, (join i).isSome ↔ (cyclic = true ∨ i.val + 1 < l)
  ends : ∀ i L, join i = some L →
    L.starts = (cluster i).O ∧ L.ends = (cluster (finRotate l i)).I
  separate : ∀ i j L M, i ≠ j → join i = some L → join j = some M →
    Disjoint (track L).nodes (track M).nodes
  interiors : ∀ i L, join i = some L → ∀ a j v,
    v ∈ (L.path a).toWalk.verts.tail.dropLast → v ∉ (cluster j).part.nodes

namespace Chain

variable {cyclic : Bool} (P : Chain D w l cyclic)

/-- Section 7.2 and the proof of Lemma C.1. An input-to-output path within cluster i. -/
def Internal (i : Fin l) (p : ArcPath D) :=
  let C := P.cluster i
  p.start ∈ C.I ∧ p.finish ∈ C.O ∧
    (∀ a ∈ p.arcs, a ∈ C.part.edges) ∧ (∀ x ∈ p.toWalk.verts, x ∈ C.part.nodes)

/-- Claims C.C and C.D. After absorbing the joining paths, keep vertices on internal
input-to-output paths. Arcs between retained vertices need not occur on such a path. -/
def VertexTrimmed :=
  ∀ i, ∀ x ∈ (P.cluster i).part.nodes, ∃ p, P.Internal i p ∧ x ∈ p.toWalk.verts

/-- Section 7.2 and Appendix D. Both vertices and arcs must occur on internal paths. -/
def Trimmed :=
  P.VertexTrimmed ∧
  ∀ i, ∀ a ∈ (P.cluster i).part.edges, ∃ p, P.Internal i p ∧ a ∈ p.arcs

/-- Section 7.2. Include a joining path only for selected outgoing indices. -/
def region (nodes links : Set (Fin l)) : Region V E :=
  ⟨{x | (∃ i ∈ nodes, x ∈ (P.cluster i).part.nodes) ∨
    ∃ i ∈ links, ∃ L, P.join i = some L ∧ L.UsesVertex x},
   {a | (∃ i ∈ nodes, a ∈ (P.cluster i).part.edges) ∨
    ∃ i ∈ links, ∃ L, P.join i = some L ∧ a ∈ (track L).edges}⟩

/-- Lemma C.1. The whole path or cycle, including the joining linkages. -/
def graph := P.region Set.univ Set.univ

/-- Lemma C.1. The returns end at inputs of the first cluster. -/
def first := (P.cluster ⟨0,P.pos⟩).I

/-- Lemma C.1. The returns start at outputs of the final cluster. -/
def last := (P.cluster ⟨l-1,Nat.sub_lt P.pos Nat.one_pos⟩).O

end Chain

/-- Section 7.2 and Appendix C. A cycle of well-linked sets includes the last linkage
back to the first cluster. Its regions also specify the permitted arcs. -/
abbrev WellLinkedCycle (D : GainMultidigraph V E G) (w l : ℕ) := Chain D w l true

/-- Lemma C.1. The cycle uses only arcs and vertices of the given union. -/
def HasCycle (D : GainMultidigraph V E G) (U : Region V E) (w l : ℕ) :=
  ∃ C : WellLinkedCycle D w l, C.graph.inside U

end GroupConstrainedIP

end GroupOptimization
