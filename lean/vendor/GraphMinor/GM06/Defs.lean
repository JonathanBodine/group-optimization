-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.Circle

/-!
# Definitions and Statements for Graph Minors VI (Disjoint Paths across a Disc)

This file formalizes the definitions and the statements of the numbered results of
N. Robertson and P. D. Seymour, *Graph Minors. VI. Disjoint paths across a disc*,
J. Combin. Theory Ser. B **41** (1986), 115–138, Sections 1–5:

- **Section 1 (pages 115–116):**
  - Divisions (`IsDivision`, `divisionUnion`), connected graphs (`IsGraphConnected`), connected
    components of graphs (`IsGraphComponent`, `graphComponents`), realizations of a division in a
    graph (`IsRealization`), feasibility of a division (`IsFeasible`), and vertex valency
    (`vertexValency`).
- **Section 2 (pages 116–119):**
  - Segments of a circle with respect to a finite vertex set (`IsSegmentOf`, `segmentsOf`), dual
    point sets $U$ (`IsDualPointSet`), crossing pairs on a circle (`CrossesOn`), the dual and
    double-dual divisions $\Delta^*$ and $\Delta^{**}$ (`dualEquivRel`, `dualDivision`,
    `doubleDualDivision`), cross-free divisions (`IsCrossFree`), the counting function
    $\Delta(x, y)$ (`divisionCount`), $\Delta$-minimizers and $\Delta^*$-maximizers, and the
    statements of (2.1)–(2.4).
- **Section 3 (pages 119–122):**
  - Closed disc spaces (`IsClosedDiscSpace`), dual drawings $G^*$ on a closed disc
    (`IsDiscDualDrawing`), peripheral vertices and regions (`ChainTerm`, `ChainTerm.IsPeripheral`),
    $(x, y)$-chains (`IsXYChain`), chain length (`chainLength`), $\Delta$-redundancy
    (`chainRedundancy`), and the statements of (3.1)–(3.3), (3.5), and (3.6).
- **Section 4 (pages 122–127):**
  - Path drawings (`IsPathDrawing`) and homotopy of paths (`PathsHomotopic`, `PathHomotopicToArc`),
    the routed forest containment problem (`HasHomotopicForestSubgraph`), the minimal boundary path
    $P(s, t, S)$ (`IsEnclosedDisc`, `IsMinimalBoundaryPath`), Reductions 1 and 2
    (`Section4Reduction1Applies`, `Section4Condition41Applies`, `Section4Reduction2Applies`),
    sub-arcs $S(a, b)$ (`cuffSubArc`), bad components (`IsBadComponent`), $C$-bases and
    interval-based components (`IsCuffBase`, `IsIntervalBasedOn`), and the statements of
    (4.1)–(4.3).
- **Section 5 (pages 127–135):**
  - Standard boundary vertex sets $M_1, M_2$ and dual boundary sets $N_1, N_2$ on `ClosedCylinder`
    (`cylinderM1Point`, `cylinderM2Point`, `cylinderM1`, `cylinderM2`, `cylinderN1Point`,
    `cylinderN2Point`, `cylinderN1`, `cylinderN2`), cylinder drawings (`IsCylinderSection5Drawing`),
    linkages $\mathcal{L}$ in $G$ (`CylinderLinkage`), feasible winding numbers $\theta$
    (`IsThetaFeasible`), strips $\Sigma_i$ and regions $R_i$ (`cylinderStrip`, `cylinderRegion`),
    graph separations (`IsGraphSeparation`), Section 5 Reductions 1–4 (`Section5ReductionStep`),
    $G$-normal curves (`IsNormalCurve`), vertex hit count $L_G(f)$ (`curveVertexHits`, `curveL`),
    helices (`IsHelix`), the potential $\phi_G(f) = \theta(f) + k^{-1} L_G(f)$ (`curvePhi`), and the
    statements of (5.1)–(5.6), (5.8)–(5.10), and (5.12).
-/

@[expose] public section

namespace GraphMinor.GM06

open Set Function Real Topology unitInterval Graph GraphMinor.Surface

universe u v w

/-! ## Section 1: Divisions, Realizations, Feasibility, and Valency (pages 115–116) -/

/-- A multigraph $G$ is *connected* if its vertex set is nonempty and any two vertices of $G$ are
joined by a walk in $G$.
Graph Minors VI, Section 1 (page 116). -/
def IsGraphConnected {α : Type u} {β : Type v} (G : Graph α β) : Prop :=
  V(G).Nonempty ∧ ∀ u ∈ V(G), ∀ v ∈ V(G), Nonempty (GraphWalk G u v)

/-- A subgraph $C$ of $G$ is a *connected component* of $G$ if $C$ is a maximal connected subgraph
of $G$.
Graph Minors VI, Section 1 (page 116). -/
def IsGraphComponent {α : Type u} {β : Type v} (C G : Graph α β) : Prop :=
  C ≤ G ∧ IsGraphConnected C ∧
    ∀ C' : Graph α β, C ≤ C' → C' ≤ G → IsGraphConnected C' → C' = C

/-- The set of connected components of a multigraph $G$. -/
def graphComponents {α : Type u} {β : Type v} (G : Graph α β) : Set (Graph α β) :=
  {C : Graph α β | IsGraphComponent C G}

/-! ## Section 2: Divisions on a Circle (pages 116–119) -/

/-- Four points $a, b, c, d \in C$ satisfy '$\{a, c\}$ *crosses* $\{b, d\}$' on $C$ if $a, b, c, d$
are distinct points of $C$ occurring in cyclic order around $C$, that is, $b$ and $d$ lie in
different connected components of $C \setminus \{a, c\}$.
Graph Minors VI, Section 2 (page 117): "If $a, b, c, d$ are distinct points of $C$ occurring in
that order, we say that $\{a, c\}$ *crosses* $\{b, d\}$." -/
def CrossesOn {S : Type u} [TopologicalSpace S] (C : Set S) (a c b d : S) : Prop :=
  a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧
  a ≠ c ∧ b ≠ d ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧
  connectedComponentIn (C \ {a, c}) b ≠ connectedComponentIn (C \ {a, c}) d

/-! ## Section 3: The Disjoint Subgraph Problem on a Disc (pages 119–122) -/


/-! ## Section 4: The Cylinder and Routed Forest Containment (pages 122–127) -/

/-! ## Section 5: Disjoint Paths along a Cylinder (pages 127–135) -/

/-- A *separation* of a graph $G$ is a pair $(G_1, G_2)$ of subgraphs of $G$ with
$V(G_1) \cup V(G_2) = V(G)$, $E(G_1) \cup E(G_2) = E(G)$, and $E(G_1) \cap E(G_2) = \emptyset$.
Graph Minors VI, Section 5 (page 128). -/
def IsGraphSeparation {α : Type u} {β : Type v} (G G₁ G₂ : Graph α β) : Prop :=
  G₁ ≤ G ∧ G₂ ≤ G ∧ V(G₁) ∪ V(G₂) = V(G) ∧ E(G₁) ∪ E(G₂) = E(G) ∧ Disjoint E(G₁) E(G₂)


end GraphMinor.GM06
