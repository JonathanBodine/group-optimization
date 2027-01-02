-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM09.Defs

/-!
# Definitions for Graph Minors XIII (The Disjoint Paths Problem)

This file formalizes the definitions of N. Robertson and P. D. Seymour,
*Graph Minors. XIII. The Disjoint Paths Problem*,
J. Combin. Theory Ser. B **63** (1995), 65–110:

- **Section 2 (pages 67–70):** Digraphs (`Digraph`), underlying undirected graphs (`Digraph.toGraph`),
  subdigraphs (`Digraph.IsSubdigraph`), induced subdigraphs `G|X` and vertex deletions `G \ X`
  (`Digraph.induce`, `Digraph.deleteVertices`, `Digraph.deleteVertex`), rooted digraphs
  (`RootedDigraph`), isomorphisms of digraphs and rooted digraphs (`Digraph.Iso`,
  `RootedDigraph.Iso`), models of graphs, digraphs, and rooted digraphs (`IsGraphModel`,
  `IsDigraphModel`, `IsRootedDigraphModel`), detail of a rooted digraph (`RootedDigraph.detail`),
  folios and `δ`-folios (`RootedDigraph.InFolio`, `RootedDigraph.InDeltaFolio`,
  `RootedDigraph.deltaFolio`, `HasSameDeltaFolio`, `HasSameDeltaFolioRel`), modellings
  (`IsDeltaFolioModelling`), separations of digraphs (`Digraph.IsSeparation`,
  `Digraph.separationOrder`), and irrelevant vertices (`IsIrrelevantVertex`).
- **Section 3 (pages 70–75):** Branch-decompositions of graphs (`IsGraphBranchDecomposition`),
  order of a tree edge (`graphBranchEdgeOrder`), width (`graphBranchDecompWidth`), and branch-width
  (`graphBranchWidth`, `GraphBranchWidthLE`), reusing `GM10.IsTernaryTree` and `GM10.leafSet`.
- **Section 5 (pages 78–83):** Generic `δ`-folios (`RootedDigraph.IsGenericDeltaFolio`,
  `IsGenericDeltaFolioRel`), edges between disjoint subgraphs (`Digraph.HasEdgeBetween`), and
  `p`-linked graphs (`IsPLinked`).
- **Section 6 (pages 83–87):** External vertex neighbourhood `N(X)` (`graphNeighborSet`).
- **Section 7 (pages 88–93):** Elementary walls of height `h` (`elementaryWallVerts`,
  `elementaryWall`), corners (`elementaryWallCorner`, `elementaryWallCorners`), perimeter
  (`elementaryWallPerimeter`), middle vertices (`elementaryWallMiddle₁`,
  `elementaryWallMiddle₂`), walls as subdivisions of elementary walls (`Wall`, `IsWallOfHeight`,
  `IsWallIn`), plane distance functions of walls (`planeWallDist`, `DistGeSub`), `H`-paths
  (reusing `GM14.IsHPathWithEnds`, `GM14.IsHPath`), and `(l, m)`-stars and external `(l, m)`-stars
  over a wall (`IsLMStarOver`, `IsExternalLMStarOver`).
- **Section 8 (pages 93–97):** Societies and crosses (reusing `GM09.Society`,
  `GM09.Society.IsCross`), trisecting subsets (`IsTrisecting`), cores (`IsCoreOf`), 4-linked
  vertices and 4-linked cores (`IsFourLinkedVertexIn`, `IsFourLinkedCore`), rural societies
  (reusing `GM09.Society.IsRuralSociety`), boundary `∂A` (`divBoundary`), divisions of a society
  (`IsSocietyDivision`), and rural divisions (`IsRuralDivision`).
- **Section 9 (pages 97–106):** Subwalls (`Wall.subwall`, `Wall.IsSubwallOf`), distance between
  subgraphs of a wall (`wallSubgraphDist`), crosses over a wall (`IsCrossOverWall`), dividing and
  non-dividing subwalls (`IsDividingSubwall`, `IsNonDividingSubwall`), compass of a wall
  (`wallCompass`), flat walls (`IsFlatWallIn`), society of a wall (`wallSociety`), and interior
  members of a division (`IsInteriorMember`).
- **Section 10 (pages 106–109):** `HypothesisC`, attachment sequences (`IsAttachmentSequence`),
  visions (`Vision`), `h`-homogeneous subwalls (`IsHomogeneousSubwall`), and the statement of
  (10.2) (`GM13Theorem102Statement`).
-/

@[expose] public section

namespace GraphMinor.GM13

open Set Function Classical
open Graph SimpleGraph
open GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09

universe u v w

/-! ## Section 2: Folios, Models, Separations, and Irrelevant Vertices (pages 67–70) -/




/-! ## Section 3: Branch-Width of a Graph (pages 70–75) -/

/-! ## Section 5: Generic Folios and `p`-Linked Graphs (pages 78–83) -/

/-! ## Section 6: External Neighbourhood `N(X)` (pages 83–87) -/

/-! ## Section 7: Elementary Walls, Walls, Distance Function, and `(l, m)`-Stars (pages 88–93) -/



/-! ## Section 8: The 2-Paths Problem, Cores, and Rural Divisions (pages 93–97) -/

/-- A society `(G, Ω)` has a cross (Graph Minors XIII, Section 8, page 93). -/
def HasCross {α : Type u} {β : Type v} (S : Society α β) : Prop :=
  ∃ P Q : Graph α β, S.IsCross P Q

/-- A subset `Z ⊆ V(G)` is trisecting in a society `(G, Ω)`
(Graph Minors XIII, Section 8, page 93):
“Let $(G, \Omega)$ be a society. A subset $Z \subseteq V(G)$ is *trisecting* if
$\bar{\Omega} \subseteq Z$, and for every $v \in V(G) - Z$ there are $\le 3$ vertices $z \in Z$ such
that there is a path of $G$ between $v$ and $z$ with no other vertex in $Z$. Thus, $V(G)$ is always
trisecting.” -/
structure IsTrisecting {α : Type u} {β : Type v} (S : Society α β) (Z : Set α) : Prop where
  /-- `Z ⊆ V(G)`. -/
  subset_V : Z ⊆ V(S.G)
  /-- `Ω̄ ⊆ Z`. -/
  bar_subset : S.Ω.bar ⊆ Z
  /-- For every `v ∈ V(G) \ Z`, at most 3 vertices `z ∈ Z` are reachable from `v` by a path in `G`
  meeting `Z` only at `z`. -/
  attach_ncard_le_three : ∀ v ∈ V(S.G) \ Z,
    {z ∈ Z | ∃ P : Graph α β, IsGraphPathWithEnds S.G P v z ∧ V(P) ∩ Z = {z}}.ncard ≤ 3

/-- A simple graph `C` is a core in `(G, Ω)` (Graph Minors XIII, Section 8, pages 93–94):
"A *core* $C$ in $(G, \Omega)$ is a simple graph with vertex set a trisecting subset $Z \subseteq
V(G)$, in which distinct $u, v \in Z$ are adjacent if and only if there is a
…
path in $G$ between $u$ and $v$ with no internal vertex in $Z$. (Note that $E(C) \not\subseteq
E(G)$ in general.)" -/
structure IsCoreOf {α : Type u} {β : Type v} {β' : Type*}
    (S : Society α β) (C : Graph α β') : Prop where
  /-- `C` is a simple graph. -/
  isSimple : IsSimpleGraph C
  /-- `E(C)` is finite. -/
  finite_E : E(C).Finite
  /-- `V(C)` is a trisecting subset of `(G, Ω)`. -/
  isTrisecting : IsTrisecting S V(C)
  /-- Distinct `u, v ∈ V(C)` are adjacent in `C` if and only if there is a path in `G` between `u`
  and `v` with no internal vertex in `V(C)`. -/
  adj_iff : ∀ u ∈ V(C), ∀ v ∈ V(C), u ≠ v →
    (C.Adj u v ↔ ∃ P : Graph α β, IsGraphPathWithEnds S.G P u v ∧ V(P) ∩ V(C) = {u, v})

/-- A vertex `v ∈ V(C)` is 4-linked in `C` (with respect to `Ω̄`)
(Graph Minors XIII, Section 8, page 94):
“If $C$ is a core, we say $v \in V(C)$ is 4-linked in $C$ if there is no separation $(A, B)$ of $C$
of order $\le 3$ with $v \in V(A) - V(B)$ and $\tilde{\Omega} \subseteq V(B)$. A core $C$ is
4-linked if every $v \in V(C)$ is 4-linked in $C$.” -/
def IsFourLinkedVertexIn {α : Type u} {β : Type v} {β' : Type*}
    (S : Society α β) (C : Graph α β') (v : α) : Prop :=
  v ∈ V(C) ∧
    ∀ A B : Graph α β', IsGraphSeparation C A B →
      (V(A) ∩ V(B)).ncard ≤ 3 → S.Ω.bar ⊆ V(B) → v ∉ V(A) \ V(B)

/-- A core `C` of `(G, Ω)` is 4-linked (Graph Minors XIII, Section 8, page 94). -/
structure IsFourLinkedCore {α : Type u} {β : Type v} {β' : Type*}
    (S : Society α β) (C : Graph α β') : Prop where
  /-- `C` is a core of `(G, Ω)`. -/
  isCore : IsCoreOf S C
  /-- Every `v ∈ V(C)` is 4-linked in `C`. -/
  fourLinked : ∀ v ∈ V(C), IsFourLinkedVertexIn S C v

/-- Given a core `C` of a society `(G, Ω)`, the core society `(C, Ω)`. -/
def coreSociety {α : Type u} {β : Type v} {β' : Type*}
    (S : Society α β) (C : Graph α β') (hC : IsCoreOf S C) : Society α β' where
  G := C
  Ω := S.Ω
  finite_V := S.finite_V.subset hC.isTrisecting.subset_V
  finite_E := hC.finite_E
  bar_subset := hC.isTrisecting.bar_subset

/-! ## Section 9: Subwalls, Dividing Subwalls, Compasses, and Flat Walls (pages 97–106) -/

/-! ## Section 10: Homogeneously Labelled Walls, Visions, and Statement (10.2) (pages 106–109) -/


end GraphMinor.GM13
