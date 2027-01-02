-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Statement
public import GraphMinor.Hypergraph.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Path

/-!
# Topological Surfaces, Curves, Discs, Drawings, and Paintings

This file defines the foundational topological notions for surfaces and graphs/hypergraphs
drawn on surfaces, shared by Graph Minors VI–IX and XI–XX:
- Standard model spaces (`EuclideanPlane`, `ClosedUnitDisc`, `OpenUnitDisc`, `UnitCircle`,
  `ClosedCylinder`) and connected/path-connected components in a subset (`componentsIn`,
  `arcComponentsIn`).
- Surfaces with boundary (`IsSurface`), closed surfaces (`IsClosedSurface`), manifold boundary
  (`bd`), topological frontier (`subBd`), cuffs (`IsCuff`), closed discs (`IsClosedDisc`), open
  discs (`IsOpenDisc`), lines (`IsLine`, `IsLineWithEnds`), $O$-arcs (`IsOArc`), and $I$-arcs
  (`IsIArc`, `IsProperIArc`).
- Parameterized curves (`Curve`), internal curves (`Curve.IsInternal`), injective curves / lines
  (`Curve.IsLine`), homotopy of curves and closed curves in a subset, null-homotopic curves and
  $O$-arcs, and simply connected subsets (`IsSimplyConnectedSet`).
- Topological drawings (`Drawing`) and paintings (`Painting`) in a surface $S$, their edges,
  regions, atoms, subdrawings, $\Gamma$-normality, restrictions $\Gamma \cap \Delta$, 2-cell
  drawings, radial drawings, dual drawings, walks and curves tracing walks, homotopy of forests,
  and the canonical bridge to `Graph` (`Drawing.toGraph`, `GraphDrawing`, `GraftDrawing`) and
  `Hypergraph` (`Painting.toHypergraph`).
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology unitInterval Graph

universe u v w

/-! ## 1. Standard Model Spaces and Components in a Subset -/

/-- The Euclidean plane $\mathbb{R}^2$, modeled as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev EuclideanPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed unit disc $\{(x, y) \in \mathbb{R}^2 : x^2 + y^2 \le 1\}$.
Graph Minors XI, Section 3 (page 74); Graph Minors XIV, Section 2 (page 25). -/
noncomputable def ClosedUnitDisc : Set EuclideanPlane :=
  Metric.closedBall 0 1

/-- The open unit disc $\{(x, y) \in \mathbb{R}^2 : x^2 + y^2 < 1\}$.
Graph Minors XI, Section 3 (page 74); Graph Minors XIV, Section 2 (page 25). -/
noncomputable def OpenUnitDisc : Set EuclideanPlane :=
  Metric.ball 0 1

/-- The unit circle $\{(x, y) \in \mathbb{R}^2 : x^2 + y^2 = 1\}$ in $\mathbb{R}^2$.
Graph Minors XI, Section 3 (page 76). -/
noncomputable def UnitCircle : Set EuclideanPlane :=
  Metric.sphere 0 1

/-- The set of connected components of a subset $F \subseteq S$. -/
noncomputable def componentsIn {S : Type u} [TopologicalSpace S] (F : Set S) : Set (Set S) :=
  (connectedComponentIn F) '' F

/-- The set of arc-wise (path) connected components of a subset $F \subseteq S$.
Graph Minors XI, Section 3 (page 74): "$U - V$ has only finitely many arc-wise connected
components, called *edges*, ..." -/
def arcComponentsIn {S : Type u} [TopologicalSpace S] (F : Set S) : Set (Set S) :=
  {C : Set S | C.Nonempty ∧ C ⊆ F ∧ IsPathConnected C ∧
    ∀ D : Set S, D ⊆ F → IsPathConnected D → C ⊆ D → D = C}

/-! ## 2. Surfaces, Boundary, Cuffs, Discs, Lines, and $O$-Arcs -/

/-- A point $x \in S$ is an *interior point* of a 2-manifold $S$ if it has an open
neighbourhood homeomorphic to the open unit disc in $\mathbb{R}^2$. -/
def IsInteriorPoint {S : Type u} [TopologicalSpace S] (x : S) : Prop :=
  ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ OpenUnitDisc)

/-- A point $x \in S$ is a *chart point* of a 2-manifold with boundary $S$ if it has an
open neighbourhood homeomorphic either to the open unit disc or to an open subset of the upper
half-plane `EuclideanHalfSpace 2`. -/
def IsManifoldPoint {S : Type u} [TopologicalSpace S] (x : S) : Prop :=
  ∃ (U : Set S) (V : Set (EuclideanHalfSpace 2)),
    IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ Nonempty (U ≃ₜ V)

/-- The *boundary* $\operatorname{bd}(\Sigma)$ of a surface $\Sigma$ is the set of points of
$\Sigma$ that do not have an open neighbourhood homeomorphic to an open disc.
Graph Minors VI, Section 1 (page 116): "A *surface* is a compact 2-manifold with boundary. ... We
generally denote a surface by $\Sigma$, and its boundary by $bd(\Sigma)$. Any component of
$bd(\Sigma)$ is called a *cuff* of $\Sigma$."
Graph Minors VII, Section 2 (page 213): "The boundary of a surface $\Sigma$ is denoted by
$\operatorname{bd}(\Sigma)$, and each component of $\operatorname{bd}(\Sigma)$ is called a
*cuff*." -/
def bd (S : Type u) [TopologicalSpace S] : Set S :=
  {x : S | ¬ IsInteriorPoint x}

/-- For a subset $\Delta \subseteq \Sigma$, its topological boundary in $\Sigma$ is
$\bar{\Delta} \cap \overline{\Sigma - \Delta}$ (the topological frontier).
Graph Minors XI, Section 3 (page 74): "If $\Delta \subseteq \Sigma$, then $\bar{\Delta}$ denotes
the closure of $\Delta$, and $\operatorname{bd}(\Delta)$ denotes
$\bar{\Delta} \cap \overline{\Sigma - \Delta}$." -/
def subBd {S : Type u} [TopologicalSpace S] (Δ : Set S) : Set S :=
  closure Δ ∩ closure (Set.univ \ Δ)

/-- A *closed disc* in $\Sigma$ is a subset $\Delta \subseteq \Sigma$ homeomorphic to
$\{(x, y) \in \mathbb{R}^2 : x^2 + y^2 \le 1\}$.
Graph Minors XI, Section 3 (pages 74–75): "$\Delta \subseteq \Sigma$ is a *closed disc* if it is
homeomorphic to $\{(x, y) : x^2 + y^2 \le 1\}$, and ... an *open disc* is defined similarly." -/
def IsClosedDisc {S : Type u} [TopologicalSpace S] (Δ : Set S) : Prop :=
  Nonempty (ClosedUnitDisc ≃ₜ Δ)

/-- The boundary $O$-arc of a closed disc $\Delta \subseteq \Sigma$, that is, its manifold boundary
$\operatorname{bd}(\Delta)$ when viewed as a surface in the subspace topology. -/
def discBd {S : Type u} [TopologicalSpace S] (Δ : Set S) : Set S :=
  Subtype.val '' (bd Δ)

/-- A subset $L \subseteq \Sigma$ is a *line with ends $u$ and $v$* if there is a homeomorphism
$f \colon [0, 1] \simeq_t L$ mapping $0$ to $u$ and $1$ to $v$.
Graph Minors VII, Section 2 (page 214); Graph Minors XI, Section 3 (page 74). -/
def IsLineWithEnds {S : Type u} [TopologicalSpace S] (L : Set S) (u v : S) : Prop :=
  ∃ f : unitInterval ≃ₜ L, (f 0).1 = u ∧ (f 1).1 = v

/-- An *$O$-arc* in $\Sigma$ is a subset $F \subseteq \Sigma$ homeomorphic to the circle $S^1$.
Graph Minors VII, Section 2 (page 214); Graph Minors XI, Section 3 (page 74):
"An *O-arc* is a subset homeomorphic to a circle." -/
def IsOArc {S : Type u} [TopologicalSpace S] (F : Set S) : Prop :=
  Nonempty (Circle ≃ₜ F)

/-! ## 3. Parameterized Curves and Homotopy -/

/-! ## 4. Drawings and Paintings in a Surface -/

/-- A *drawing* $\Gamma = (U, V)$ in a topological space $\Sigma$: $V \subseteq U \subseteq \Sigma$,
$U$ is closed, $V$ is finite, $U - V$ has finitely many arc-wise connected components (called
*edges*), and for every edge $e$, either $\bar{e}$ is a line whose set of ends is $\bar{e} \cap V$
(with 2 distinct ends), or $\bar{e}$ is an $O$-arc and $|\bar{e} \cap V| = 1$.
Graph Minors XI, Section 3 (page 74): "A *drawing* in $\Sigma$ is a pair $(U, V)$, where
$V \subseteq U \subseteq \Sigma$, $U$ is closed, $V$ is finite, $U - V$ has only finitely many
arc-wise connected components, called *edges*, and for every edge $e$, either $\bar{e}$ is a line
whose set of ends is $\bar{e} \cap V$, or $\bar{e}$ is an $O$-arc and $|\bar{e} \cap V| = 1$."
Graph Minors VII, Section 2 (page 214); Graph Minors VIII, Section 5 (page 262);
Graph Minors XI, Section 3 (page 74); Graph Minors XII, Section 1 (page 240);
Graph Minors XIV, Section 2 (page 26). -/
structure Drawing (S : Type u) [TopologicalSpace S] where
  /-- The underlying closed subset $U(\Gamma) \subseteq \Sigma$ of the drawing. -/
  U : Set S
  /-- The finite set of vertices $V(\Gamma) \subseteq U(\Gamma)$. -/
  V : Set S
  /-- Every vertex lies in $U(\Gamma)$. -/
  V_subset_U : V ⊆ U
  /-- $U(\Gamma)$ is closed in $\Sigma$. -/
  isClosed_U : IsClosed U
  /-- $V(\Gamma)$ is finite. -/
  finite_V : V.Finite
  /-- $U(\Gamma) \setminus V(\Gamma)$ has only finitely many arc-wise connected components
  (edges). -/
  finite_edges : (arcComponentsIn (U \ V)).Finite
  /-- Each edge $e$ has closure $\bar{e}$ either a line with ends $\bar{e} \cap V$ of size 2, or an
  $O$-arc with $|\bar{e} \cap V| = 1$. -/
  edge_cond : ∀ e ∈ arcComponentsIn (U \ V),
    (∃ u v : S, u ≠ v ∧ closure e ∩ V = {u, v} ∧ IsLineWithEnds (closure e) u v) ∨
    (∃ u : S, closure e ∩ V = {u} ∧ IsOArc (closure e))

namespace Drawing

variable {S : Type u} [TopologicalSpace S]

/-- The set of *edges* $E(\Gamma)$ of a drawing $\Gamma$, defined as the arc-wise connected
components of $U(\Gamma) \setminus V(\Gamma)$.
Graph Minors VII, Section 2 (page 214); Graph Minors XI, Section 3 (page 74). -/
def E (Γ : Drawing S) : Set (Set S) :=
  arcComponentsIn (Γ.U \ Γ.V)

/-- A drawing $\Gamma'$ is a *subdrawing* of $\Gamma$ ($\Gamma' \subseteq \Gamma$) if
$V(\Gamma') \subseteq V(\Gamma)$ and $E(\Gamma') \subseteq E(\Gamma)$.
Graph Minors XI, Section 3 (page 74). -/
def IsSubdrawing (Γ' Γ : Drawing S) : Prop :=
  Γ'.V ⊆ Γ.V ∧ Γ'.E ⊆ Γ.E

/-- Every drawing $\Gamma$ in $\Sigma$ canonically defines an abstract graph
`Γ.toGraph : Graph S (Set S)` with vertex set $V(\Gamma)$, edge set $E(\Gamma)$, and link relation
$\bar{e} \cap V(\Gamma) = \{x, y\}$.
Graph Minors XI, Section 3 (page 74): "If $\Gamma$ is a drawing, then $V(\Gamma)$, $E(\Gamma)$ and
the incidence relation between them define a graph, and in this sense we may regard $\Gamma$ as a
graph, and use graph-theoretic terminology for drawings." -/
def toGraph (Γ : Drawing S) : Graph S (Set S) where
  vertexSet := Γ.V
  edgeSet := Γ.E
  IsLink e x y := e ∈ Γ.E ∧ x ∈ Γ.V ∧ y ∈ Γ.V ∧ closure e ∩ Γ.V = {x, y}
  isLink_symm _ _ := ⟨fun _ _ h => ⟨h.1, h.2.2.1, h.2.1, by rw [Set.pair_comm, h.2.2.2]⟩⟩
  eq_or_eq_of_isLink_of_isLink {e x y v w} h1 h2 := by
    have hpair : ({x, y} : Set S) = {v, w} := h1.2.2.2.symm.trans h2.2.2.2
    have hx := Set.mem_insert x {y}
    rw [hpair] at hx
    exact Set.mem_insert_iff.mp hx
  edge_mem_iff_exists_isLink e := by
    constructor
    · intro he
      rcases Γ.edge_cond e he with ⟨u, v, _, hcap, _⟩ | ⟨u, hcap, _⟩
      · have hu : u ∈ Γ.V := by
          have : u ∈ closure e ∩ Γ.V := by rw [hcap]; exact Set.mem_insert u {v}
          exact this.2
        have hv : v ∈ Γ.V := by
          have : v ∈ closure e ∩ Γ.V := by rw [hcap]; exact Set.mem_insert_of_mem u rfl
          exact this.2
        exact ⟨u, v, he, hu, hv, hcap⟩
      · have hu : u ∈ Γ.V := by
          have : u ∈ closure e ∩ Γ.V := by rw [hcap]; exact Set.mem_singleton u
          exact this.2
        exact ⟨u, u, he, hu, hu, by rw [Set.pair_eq_singleton, hcap]⟩
    · rintro ⟨_, _, he, _, _, _⟩
      exact he
  left_mem_of_isLink _ _ _ h := h.2.1

end Drawing

/-- A *drawing of an abstract graph* $G : \operatorname{Graph} \alpha \beta$ in a surface $\Sigma$
is a topological drawing $\Gamma$ in $\Sigma$ together with a graph isomorphism between $G$ and
`Γ.toGraph`.
Graph Minors VI, Section 1 (page 116); Graph Minors VIII, Section 5 (page 262). -/
structure GraphDrawing {α : Type u} {β : Type v} (G : Graph α β)
    (S : Type w) [TopologicalSpace S] where
  /-- The topological drawing $\Gamma$ in $\Sigma$. -/
  drawing : Drawing S
  /-- The isomorphism between the abstract graph $G$ and the geometric graph `drawing.toGraph`. -/
  iso : Iso G drawing.toGraph

/-! ## 5. Paintings and Radial / Dual Drawings -/


/-! ## 6. Walks in Drawings, Tracing Curves, and Homotopy of Walks and Forests -/

/-- A *walk* $W = v_0, e_1, v_1, \dots, e_t, v_t$ in an abstract multigraph $G : \operatorname{Graph} \alpha \beta$.
Graph Minors XI, Section 3 (pages 76–77): "A walk in a drawing $\Gamma$ is a finite sequence
$v_0, e_1, v_1, e_2, \dots, e_t, v_t$ with $t \ge 0$, where $v_0, v_1, \dots, v_t$ are vertices of
$\Gamma$, $e_1, e_2, \dots, e_t$ are edges, and for ... $1 \le i \le t$ the ends of $e_i$ are
$v_{i-1}, v_i$." -/
inductive GraphWalk {α : Type u} {β : Type v} (G : Graph α β) : α → α → Type (max u v)
  | nil {v : α} (hv : v ∈ V(G)) : GraphWalk G v v
  | cons {u v w : α} {e : β} (hlink : G.IsLink e u v) (rest : GraphWalk G v w) :
      GraphWalk G u w

namespace GraphWalk

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The list of vertices visited by a walk $W$. -/
def support {u v : α} : GraphWalk G u v → List α
  | .nil _ => [u]
  | .cons _ rest => u :: rest.support

/-- The list of edges traversed by a walk $W$. -/
def edges {u v : α} : GraphWalk G u v → List β
  | .nil _ => []
  | .cons (e := e) _ rest => e :: rest.edges

/-- The length $t$ of a walk $W$.
Graph Minors XI, Section 3 (page 76). -/
def length {u v : α} (W : GraphWalk G u v) : ℕ :=
  W.edges.length

/-- A walk is *simple* (a path) if all its vertices $v_0, v_1, \dots, v_t$ are distinct.
Graph Minors XI, Section 3 (page 76). -/
def IsSimple {u v : α} (W : GraphWalk G u v) : Prop :=
  W.support.Nodup

end GraphWalk

end GraphMinor.Surface
