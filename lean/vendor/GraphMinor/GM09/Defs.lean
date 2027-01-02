-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.PlaneOrientation
public import GraphMinor.GM06.Defs

/-!
# Definitions of Graph Minors IX

This file formalizes the definitions of N. Robertson and P. D. Seymour,
*Graph Minors. IX. Disjoint crossed paths*, J. Combin. Theory Ser. B **49** (1990) 40–77.

## Contents

- **Section 1 (pages 40–42):** Cyclic permutations (`CyclicPerm`), restrictions (`Ω | X`),
  `Ω`-clockwise sequences (`IsClockwiseSeq`), crossing pairs (`Crosses`), intervals `Ω(v₁, v₂)`
  (`interval`), fences (`IsFence`), societies (`Society`), `Ω`-paths (`IsOmegaPath`),
  fences for sets of `Ω`-paths (`IsFenceFor`), transactions (`IsTransaction`), peripheral paths
  (`IsPeripheralIn`), crooked transactions (`IsCrookedTransaction`), neighborhoods (`Neighborhood`),
  rural neighborhoods (`IsRural`), separations of societies (`IsSocietySeparation`), compositions
  (`IsComposition`), and sophistication (`HasSophisticationLE`, `sophistication`).
- **Section 2 (pages 43–46):** Avoiding and catching (`Avoids`, `Catches`), `X → Y` paths
  (`IsFromToPath`), `X' ⇒ Y'` with respect to `X, Y` (`RedirectsTo`), `k`-separations and internal
  `k`-separations (`IsKSeparation`, `IsInternalKSeparation`, `IsKConnected`,
  `IsInternallyKConnected`), crosses and tripods (`IsCross`, `IsTripod`), and rural societies
  (`IsRuralSociety`).
- **Section 3 (pages 46–48):** Attachments `P` to `P_set` (`IsAttachment`), feet and legs (`IsFoot`,
  `IsLeg`), switches (`IsSwitch`), exchangeable attachments (`IsExchangeableAttachment`),
  overpasses (`IsOverpass`), and overpass attachments (`IsOverpassAttachment`).
- **Section 4 (pages 49–52):** Non-separating and separating `Ω`-paths (`IsNonSeparatingOmegaPath`,
  `IsSeparatingOmegaPath`), Statement **S** (`StatementS`), `W(Q_set)` (`uncoveredSet`),
  half-covered paths (`IsHalfCovered`), and `Ω`-paths in order (`AreInOrder`).
- **Section 6 (pages 55–58):** `U(P)`, `U(P_set)`, and `C(P_set)` (`peripheralIntervalSet`,
  `transactionPeripheralUnion`, `coveredComponentUnion`).
- **Section 7 (pages 58–60):** Crosscap, leap, and doublecross transactions
  (`IsCrosscapTransaction`, `IsLeapTransaction`, `IsDoublecrossTransaction`).
- **Section 8 (pages 60–62):** Linear decompositions of a society and their depth
  (`HasLinearDecompositionOfDepthLE`).
- **Section 10 (pages 63–67):** Presentations `(Σ, Γ, Δ, Δ₀)` of a rural neighborhood
  (`Presentation`), `s`-nests (`IsNest`), breadth `≥ s` (`HasBreadthGe`), and weakly-linked and
  linked subsets of `Ω̄` (`IsWeaklyLinked`, `IsLinked`).
- **Section 11 (pages 67–77):** `Δ(P)` (`IsPathDisc`), prominences (`IsProminence`), lawns
  (`IsLawn`), walls and internal/external/wall edges (`wallDisc`, `wall`, `IsInternalEdge`,
  `IsExternalEdge`, `IsWallEdge`), triangles (`IsTriangle`), parks (`IsParkOf`, `IsPark`),
  consolidations and their cores (`IsConsolidation`, `consolidationCore`), patterns of transactions
  (`transactionPattern`), segregations of a society (`IsSocietySegregation`), arrangements in a
  closed disc (`IsDiscArrangement`), and feasible segregations (`IsFeasibleSegregation`).
-/

@[expose] public section

namespace GraphMinor.GM09

open Set Topology Graph GraphMinor.Surface GraphMinor.GM06

universe u v w

/-! ## Section 1: Cyclic permutations, societies, transactions, and rural neighborhoods (pages 40–42) -/

/-- A cyclic permutation `Ω` of a finite set `Ω̄` (`bar`)
(Graph Minors IX, Section 1, page 41: "Let $\Omega$ be a cyclic permutation of the elements of some finite set; we denote this set
by $\bar{\Omega}$. We denote the image under $\Omega$ of $x \in \bar{\Omega}$ by $\Omega(x)$"). -/
structure CyclicPerm (α : Type u) where
  /-- The underlying finite set `Ω̄`. -/
  bar : Set α
  /-- The permutation map `Ω(x)`. -/
  toFun : α → α
  /-- `Ω̄` is finite. -/
  finite_bar : bar.Finite
  /-- `Ω` is a bijection from `Ω̄` to `Ω̄`. -/
  bijOn : BijOn toFun bar bar
  /-- `Ω` acts transitively as a single cycle on `Ω̄`. -/
  single_orbit : ∀ x ∈ bar, ∀ y ∈ bar, ∃ k : ℕ, (toFun^[k]) x = y

instance {α : Type u} : CoeFun (CyclicPerm α) (fun _ => α → α) :=
  ⟨CyclicPerm.toFun⟩

namespace CyclicPerm

variable {α : Type u} (Ω : CyclicPerm α)

/-- `y` is the first term of the sequence `Ω(x), Ω(Ω(x)), …` which belongs to `X`
(Graph Minors IX, Section 1, page 41). -/
def FirstHitIn (X : Set α) (x y : α) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ (Ω.toFun^[k]) x = y ∧ y ∈ X ∧ ∀ j : ℕ, 1 ≤ j → j < k → (Ω.toFun^[j]) x ∉ X

/-- "Let $v_1, ..., v_k \in \bar{\Omega}$ be distinct. We say that $(v_1, v_2, ..., v_k)$ is
$\Omega$-*clockwise* (or more briefly, *clockwise*, when the dependence on $\Omega$ is to be
understood) if $\Omega'(v_1) = v_2$, $\Omega'(v_2) = v_3$, ..., $\Omega'(v_k) = v_1$ where
$\Omega' = \Omega \mid X$" with `X = {v₁, …, v_k}`
(Graph Minors IX, Section 1, page 41). -/
def IsClockwiseSeq (L : List α) : Prop :=
  L.Nodup ∧ (∀ v ∈ L, v ∈ Ω.bar) ∧
    ∀ (i : ℕ) (hi : i < L.length),
      Ω.FirstHitIn {v | v ∈ L} (L[i]) (L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))

/-- `(v₁, v₂, v₃)` is `Ω`-clockwise (Graph Minors IX, Section 1, page 41). -/
def IsClockwise3 (v₁ v₂ v₃ : α) : Prop :=
  Ω.IsClockwiseSeq [v₁, v₂, v₃]

/-- `(v₁, v₂, v₃, v₄)` is `Ω`-clockwise (Graph Minors IX, Section 1, page 41). -/
def IsClockwise4 (v₁ v₂ v₃ v₄ : α) : Prop :=
  Ω.IsClockwiseSeq [v₁, v₂, v₃, v₄]

/-- "If $v_1, v_2, v_3, v_4 \in \bar{\Omega}$ are distinct and one of $(v_1, v_2, v_3, v_4)$,
$(v_4, v_3, v_2, v_1)$ is clockwise, we say that $\{v_1, v_3\}$ *crosses* $\{v_2, v_4"
(Graph Minors IX, Section 1, page 41). -/
def Crosses (v₁ v₃ v₂ v₄ : α) : Prop :=
  Ω.IsClockwiseSeq [v₁, v₂, v₃, v₄] ∨ Ω.IsClockwiseSeq [v₄, v₃, v₂, v₁]

/-- "If $v_1, v_2 \in \bar{\Omega}$ are distinct, we define $$\Omega(v_1, v_2) = \{v \in
\bar{\Omega} - \{v_1, v_2\} : (v_1, v, v_2) \text{ is clockwise}"
(Graph Minors IX, Section 1, page 41). -/
def interval (v₁ v₂ : α) : Set α :=
  {v ∈ Ω.bar \ {v₁, v₂} | Ω.IsClockwise3 v₁ v v₂}

end CyclicPerm

/-! ### Graph operations, subgraphs, paths, and separations (Section 1, pages 41–42) -/

/-- `P` is a path in `G` with ends `a` and `b`: `P ≤ G` and the vertices and edges of `P` are those
of a simple walk of `G` between `a` and `b` (Graph Minors IX, Section 1, page 41). -/
def IsGraphPathWithEnds {α : Type u} {β : Type v} (G P : Graph α β) (a b : α) : Prop :=
  P ≤ G ∧ ∃ W : GraphWalk P a b, W.IsSimple ∧
    V(P) = {x | x ∈ W.support} ∧ E(P) = {e | e ∈ W.edges}

/-- The union `G₁ ∪ G₂` of two subgraphs of a graph `G`, with vertex set `V(G₁) ∪ V(G₂)` and edge
set `E(G₁) ∪ E(G₂)` (Graph Minors IX, Section 1, page 41). -/
def subgraphUnion {α : Type u} {β : Type v} (G G₁ G₂ : Graph α β) : Graph α β :=
  (G.induce (V(G₁) ∪ V(G₂))).restrict (E(G₁) ∪ E(G₂))

/-- The intersection `G₁ ∩ G₂` of two subgraphs of a graph `G`, with vertex set `V(G₁) ∩ V(G₂)` and
edge set `E(G₁) ∩ E(G₂)` (Graph Minors IX, Section 1, page 41). -/
def subgraphInter {α : Type u} {β : Type v} (G G₁ G₂ : Graph α β) : Graph α β :=
  (G.induce (V(G₁) ∩ V(G₂))).restrict (E(G₁) ∩ E(G₂))

/-- `G \ X`, the subgraph obtained from `G` by deleting a set `X` of vertices and all incident
edges (Graph Minors IX, Section 2, page 43). -/
def deleteVertices {α : Type u} {β : Type v} (G : Graph α β) (X : Set α) : Graph α β :=
  G.induce (V(G) \ X)

/-- The point in `S` representing a vertex `v` in a graph drawing `Γ : GraphDrawing G S` (as a
singleton set `{x}` when `v ∈ V(G)` and `∅` otherwise). -/
def graphDrawingVertexSet {α : Type u} {β : Type v} {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ : GraphDrawing G S) (v : α) : Set S :=
  {x : S | ∃ hv : v ∈ V(G), (Γ.iso.vertexEquiv ⟨v, hv⟩).1 = x}

/-- The edge arc in `S` representing an edge `e` in a graph drawing `Γ : GraphDrawing G S`. -/
def graphDrawingEdgeSet {α : Type u} {β : Type v} {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ : GraphDrawing G S) (e : β) : Set S :=
  ⋃ (he : e ∈ E(G)), (Γ.iso.edgeEquiv ⟨e, he⟩).1

/-- The underlying point set `U(Γ(P))` of a subgraph `P ≤ G` in a graph drawing `Γ`. -/
def graphDrawingSubgraphU {α : Type u} {β : Type v} {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ : GraphDrawing G S) (P : Graph α β) : Set S :=
  (⋃ v ∈ V(P), graphDrawingVertexSet Γ v) ∪ (⋃ e ∈ E(P), closure (graphDrawingEdgeSet Γ e))

/-- "A society is a pair $(G, \Omega)$ where $G$ is a graph and $\Omega$ is a cyclic permutation
in $V(G)$"
(Graph Minors IX, Section 1, page 41). Graphs in the paper are finite. -/
structure Society (α : Type u) (β : Type v) where
  /-- The underlying graph `G`. -/
  G : Graph α β
  /-- The cyclic permutation `Ω` in `V(G)`. -/
  Ω : CyclicPerm α
  /-- `V(G)` is finite. -/
  finite_V : V(G).Finite
  /-- `E(G)` is finite. -/
  finite_E : E(G).Finite
  /-- `Ω̄ ⊆ V(G)`. -/
  bar_subset : Ω.bar ⊆ V(G)

namespace Society

variable {α : Type u} {β : Type v} (S : Society α β)

/-- `P` is an `Ω`-path in `(G, Ω)` with ends `a, b` (Graph Minors IX, Section 1, page 41:
"If $(G, \Omega)$ is a society we say that $P$ is an $\Omega$-*path* if $P$ is a path in $G$
with ends distinct and both in $\bar{\Omega}$"). -/
def IsOmegaPathWithEnds (P : Graph α β) (a b : α) : Prop :=
  IsGraphPathWithEnds S.G P a b ∧ a ≠ b ∧ a ∈ S.Ω.bar ∧ b ∈ S.Ω.bar

/-- "A separation of a society $(G, \Omega)$ is a separation $(G_1, G_2)$ of $G$ such that
$\bar{\Omega} \subseteq V(G_2)$"
(Graph Minors IX, Section 1, page 42). -/
def IsSocietySeparation (G₁ G₂ : Graph α β) : Prop :=
  IsGraphSeparation S.G G₁ G₂ ∧ S.Ω.bar ⊆ V(G₂)

end Society

/-- "We say that $(G, \Omega, \Omega_0)$ is a *neighborhood* if $G$ is a graph and $\Omega,
\Omega_0$ are both cyclic permutations in $V(G)$" (Graph Minors IX, Section 1, page 42). -/
structure Neighborhood (α : Type u) (β : Type v) where
  /-- The underlying graph `G`. -/
  G : Graph α β
  /-- The outer cyclic permutation `Ω` in `V(G)`. -/
  Ω : CyclicPerm α
  /-- The inner cyclic permutation `Ω₀` in `V(G)`. -/
  Ω₀ : CyclicPerm α
  /-- `V(G)` is finite. -/
  finite_V : V(G).Finite
  /-- `E(G)` is finite. -/
  finite_E : E(G).Finite
  /-- `Ω̄ ⊆ V(G)`. -/
  bar_subset : Ω.bar ⊆ V(G)
  /-- `Ω̄₀ ⊆ V(G)`. -/
  bar₀_subset : Ω₀.bar ⊆ V(G)

/-- A cyclic permutation `Ω` of a finite subset of an `O`-arc `C` agrees with a homeomorphism
`φ : Circle ≃ₜ C` (orienting `C`) under `ν : α → S` if the cyclic order of `Ω` on `Ω̄` matches the
circular order on `Circle` induced by `φ` (Graph Minors IX, Section 1, page 42). -/
def AgreesWithOArcHomeo {S : Type w} [TopologicalSpace S] {α : Type u}
    (ν : α → S) (Ω : CyclicPerm α) (C : Set S) (φ : Circle ≃ₜ C) : Prop :=
  (∀ v ∈ Ω.bar, ν v ∈ C) ∧
    ∀ v₁ v₂ v₃ : α, Ω.IsClockwise3 v₁ v₂ v₃ →
      ∃ (t₁ t₂ t₃ : ℝ), t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + 2 * Real.pi ∧
        (φ (Circle.exp t₁)).1 = ν v₁ ∧
        (φ (Circle.exp t₂)).1 = ν v₂ ∧
        (φ (Circle.exp t₃)).1 = ν v₃

/-- Clockwise agreement for a `GraphDrawing Γ` on an `O`-arc `C` via `φ : Circle ≃ₜ C`. -/
def DrawingAgreesWithOArcHomeo {S : Type w} [TopologicalSpace S] {α : Type u} {β : Type v}
    {G : Graph α β} (Γ : GraphDrawing G S) (Ω : CyclicPerm α) (C : Set S)
    (φ : Circle ≃ₜ C) : Prop :=
  (∀ v ∈ Ω.bar, graphDrawingVertexSet Γ v ⊆ C) ∧
    ∀ v₁ v₂ v₃ : α, Ω.IsClockwise3 v₁ v₂ v₃ →
      ∃ (t₁ t₂ t₃ : ℝ), t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + 2 * Real.pi ∧
        (φ (Circle.exp t₁)).1 ∈ graphDrawingVertexSet Γ v₁ ∧
        (φ (Circle.exp t₂)).1 ∈ graphDrawingVertexSet Γ v₂ ∧
        (φ (Circle.exp t₃)).1 ∈ graphDrawingVertexSet Γ v₃

/-- "Let $\Sigma$ be a plane, with some orientation called “clockwise.” We say that a
neighborhood $(G, \Omega, \Omega_0)$ is *rural* if $G$ has a drawing $\Gamma$ in $\Sigma$
without crossings (so $G$ is planar) and there are closed discs $\Delta_0 \subseteq \Delta
\subseteq \Sigma$, such that (i) the drawing $\Gamma$ uses no point of $\Sigma$ outside
$\Delta$, and none in the interior of $\Delta_0$, and (ii) for $v \in V(G)$, the point of
$\Sigma$ representing $v$ in the drawing $\Gamma$ lies in $bd(\Delta)$ (respectively,
$bd(\Delta_0)$) if and only if $v \in \bar{\Omega}$ (respectively, $v \in \bar{\Omega}_0$),
and the cyclic permutation of $\bar{\Omega}$ (respectively, $\bar{\Omega}_0$) obtained from
the clockwise orientation of $bd(\Delta)$ (respectively, $bd(\Delta_0)$) coincides (in the
natural sense) with $\Omega$ (respectively, $\Omega_0$)."
(Graph Minors IX, Section 1, page 42). -/
def Neighborhood.IsRural {α : Type u} {β : Type v} (N : Neighborhood α β) : Prop :=
  ∃ (Γ : GraphDrawing N.G EuclideanPlane) (Δ Δ₀ : Set EuclideanPlane),
    IsClosedDisc Δ ∧ Δ₀ ⊆ Δ ∧ Γ.drawing.U ⊆ Δ \ interior Δ₀ ∧
    (∀ v ∈ V(N.G), (graphDrawingVertexSet Γ v ⊆ subBd Δ ↔ v ∈ N.Ω.bar)) ∧
    (∀ v ∈ V(N.G), (graphDrawingVertexSet Γ v ⊆ subBd Δ₀ ↔ v ∈ N.Ω₀.bar)) ∧
    (∃ φ : Circle ≃ₜ subBd Δ,
      IsClockwiseDiscHomeo Δ φ ∧ DrawingAgreesWithOArcHomeo Γ N.Ω (subBd Δ) φ) ∧
    ((Δ₀ = ∅ ∧ N.Ω₀.bar = ∅) ∨
      (IsClosedDisc Δ₀ ∧
        ∃ φ₀ : Circle ≃ₜ subBd Δ₀,
          IsClockwiseDiscHomeo Δ₀ φ₀ ∧ DrawingAgreesWithOArcHomeo Γ N.Ω₀ (subBd Δ₀) φ₀))

/-! ## Section 2: Two Crossing Paths (pages 43–46) -/

/-- "If $P$ is a path in a graph $G$ and $Z \subseteq V(G)$ with $Z \cap V(P) = \emptyset$, we
say that $P$ *avoids* $Z$" (Graph Minors IX, Section 2, page 43). -/
def Avoids {α : Type u} {β : Type v} (P : Graph α β) (Z : Set α) : Prop :=
  Disjoint Z V(P)

/-- "We say that $Z$ *catches* $G$ if $Z \subseteq V(G)$ and $Z \cap V(G') \ne \emptyset$ for
every component $G'$ of $G$" (Graph Minors IX, Section 2, page 43). -/
def Catches {α : Type u} {β : Type v} (Z : Set α) (G : Graph α β) : Prop :=
  Z ⊆ V(G) ∧ ∀ G' ∈ graphComponents G, (Z ∩ V(G')).Nonempty

/-- "Let $G$ be a graph and let $X, Y \subseteq V(G)$. By an $X \to Y$ path in $G$ we mean a path
with initial vertex and no other in $X$, and with terminal vertex and no other in $Y$"
(Graph Minors IX, Section 2, page 44). -/
def IsFromToPathWithEnds {α : Type u} {β : Type v} (G P : Graph α β) (X Y : Set α)
    (x y : α) : Prop :=
  IsGraphPathWithEnds G P x y ∧ V(P) ∩ X = {x} ∧ V(P) ∩ Y = {y}

/-- `P` is an `X → Y` path in `G` (Graph Minors IX, Section 2, page 44). -/
def IsFromToPath {α : Type u} {β : Type v} (G P : Graph α β) (X Y : Set α) : Prop :=
  ∃ x y : α, IsFromToPathWithEnds G P X Y x y

/-- "Let $X' \subseteq X$ and $Y' \subseteq Y$ be such that $|X'| = |Y'|$. We write $X'
\Rightarrow Y'$ (with respect to $X, Y$) if there are $|X'|$ mutually disjoint $X \to Y$
paths of $G$ from $X'$ to $Y'$"
(Graph Minors IX, Section 2, page 44). -/
def RedirectsTo {α : Type u} {β : Type v} (G : Graph α β) (X Y X' Y' : Set α) : Prop :=
  X' ⊆ X ∧ Y' ⊆ Y ∧ X'.ncard = Y'.ncard ∧
    ∃ P : Fin X'.ncard → Graph α β,
      Pairwise (fun i j => Disjoint V(P i) V(P j)) ∧
      ∀ i : Fin X'.ncard, ∃ x ∈ X', ∃ y ∈ Y', IsFromToPathWithEnds G (P i) X Y x y

/-- "Let $(G, \Omega)$ be a society, and let $(G_1, G_2)$ be a separation of $(G, \Omega)$. Let
$k \ge 0$ be an integer. We say that $(G_1, G_2)$ is a *$k$-separation* of $(G, \Omega)$ if
$|V(G_1 \cap G_2)| \le k$, and $V(G_2) \ne V(G)$" (Graph Minors IX, Section 2, page 44). -/
def Society.IsKSeparation {α : Type u} {β : Type v} (S : Society α β) (k : ℕ)
    (G₁ G₂ : Graph α β) : Prop :=
  S.IsSocietySeparation G₁ G₂ ∧ (V(G₁) ∩ V(G₂)).ncard ≤ k ∧ V(G₂) ≠ V(S.G)

/-- "A $k$-separation is *internal* if $|V(G)| \ge |V(G_2)| + 2$"
(Graph Minors IX, Section 2, page 44). -/
def Society.IsInternalKSeparation {α : Type u} {β : Type v} (S : Society α β) (k : ℕ)
    (G₁ G₂ : Graph α β) : Prop :=
  S.IsKSeparation k G₁ G₂ ∧ V(G₂).ncard + 2 ≤ V(S.G).ncard

/-- "We say that $(G, \Omega)$ is *$k$-connected* if it has no $k'$-separation for $k' < k$, and
*internally $k$-connected* if it has no internal $k'$-separation for $k' < k$"
(Graph Minors IX, Section 2, page 44). -/
def Society.IsKConnected {α : Type u} {β : Type v} (S : Society α β) (k : ℕ) : Prop :=
  ∀ k' < k, ∀ G₁ G₂ : Graph α β, ¬ S.IsKSeparation k' G₁ G₂

/-- "Let $P_1, P_2$ be disjoint $\Omega$-paths in $(G, \Omega)$, where $P_i$ has ends $s_i, t_i$
($i = 1, 2$). If $\{s_1, t_1\}$ crosses $\{s_2, t_2\}$, we say that $P_1$ *crosses* $P_2$,
and that $\{P_1, P_2\}$ is a *cross" (Graph Minors IX, Section 2, page 44). -/
def Society.OmegaPathsCross {α : Type u} {β : Type v} (S : Society α β)
    (P₁ P₂ : Graph α β) : Prop :=
  Disjoint V(P₁) V(P₂) ∧
    ∃ s₁ t₁ s₂ t₂ : α,
      S.IsOmegaPathWithEnds P₁ s₁ t₁ ∧
      S.IsOmegaPathWithEnds P₂ s₂ t₂ ∧
      S.Ω.Crosses s₁ t₁ s₂ t₂

/-- `{P₁, P₂}` is a cross in `(G, Ω)` (Graph Minors IX, Section 2, page 44). -/
def Society.IsCross {α : Type u} {β : Type v} (S : Society α β) (P₁ P₂ : Graph α β) : Prop :=
  S.OmegaPathsCross P₁ P₂

/-- "Now let $u, v$ be distinct vertices of $G$, and let $P_1, P_2, P_3$ all be paths between $u$
and $v$, mutually disjoint except for $u$ and $v$. We say that $\{P_1, P_2, P_3\}$ is a
*tripod* in $(G, \Omega)$ if there is an internal vertex $s_i$ of $P_i$ ($i = 1, 2, 3$), and
there exist $t_1, t_2, t_3 \in \bar{\Omega}$ such that $\{s_1, s_2, s_3\} \Rightarrow \{t_1,
t_2, t_3\}$ with respect to $V(P_1 \cup P_2 \cup P_3), \bar{\Omega}$"
(Graph Minors IX, Section 2, page 44). -/
def Society.IsTripod {α : Type u} {β : Type v} (S : Society α β) (P₁ P₂ P₃ : Graph α β) : Prop :=
  ∃ u v : α, u ≠ v ∧
    IsGraphPathWithEnds S.G P₁ u v ∧
    IsGraphPathWithEnds S.G P₂ u v ∧
    IsGraphPathWithEnds S.G P₃ u v ∧
    V(P₁) ∩ V(P₂) = {u, v} ∧
    V(P₁) ∩ V(P₃) = {u, v} ∧
    V(P₂) ∩ V(P₃) = {u, v} ∧
    ∃ s₁ ∈ V(P₁) \ {u, v}, ∃ s₂ ∈ V(P₂) \ {u, v}, ∃ s₃ ∈ V(P₃) \ {u, v},
    ∃ t₁ ∈ S.Ω.bar, ∃ t₂ ∈ S.Ω.bar, ∃ t₃ ∈ S.Ω.bar,
      RedirectsTo S.G (V(P₁) ∪ V(P₂) ∪ V(P₃)) S.Ω.bar {s₁, s₂, s₃} {t₁, t₂, t₃}

/-- "A society $(G, \Omega)$ is rural if $(G, \Omega, \Omega_0)$ is rural where $\bar{\Omega}_0 =
\emptyset$"
(Graph Minors IX, Section 2, page 45). -/
def Society.IsRuralSociety {α : Type u} {β : Type v} (S : Society α β) : Prop :=
  ∃ (Ω₀ : CyclicPerm α) (h₀ : Ω₀.bar ⊆ V(S.G)),
    Ω₀.bar = ∅ ∧ (Neighborhood.mk S.G S.Ω Ω₀ S.finite_V S.finite_E S.bar_subset h₀).IsRural

/-! ## Section 3: Attachments (pages 46–48) -/


/-! ## Section 10: Exploiting a Rural Neighborhood (pages 63–67) -/

/-- A *presentation* `(Γ, Δ, Δ₀)` of a rural neighborhood `(G, Ω, Ω₀)` in the plane
(Graph Minors IX, Section 10, page 63). -/
structure Presentation {α : Type u} {β : Type v} (N : Neighborhood α β) where
  /-- The drawing `Γ` of `G` in `EuclideanPlane`. -/
  Γ : GraphDrawing N.G EuclideanPlane
  /-- The outer closed disc `Δ ⊆ EuclideanPlane`. -/
  Δ : Set EuclideanPlane
  /-- The inner closed disc `Δ₀ ⊆ Δ` (or `∅` when `Ω̄₀ = ∅`). -/
  Δ₀ : Set EuclideanPlane
  /-- `Δ` is a closed disc. -/
  isClosedDisc_Δ : IsClosedDisc Δ
  /-- `Δ₀ ⊆ Δ`. -/
  Δ₀_subset_Δ : Δ₀ ⊆ Δ
  /-- `U(Γ) ⊆ Δ \ interior Δ₀`. -/
  U_subset : Γ.drawing.U ⊆ Δ \ interior Δ₀
  /-- `v ∈ Ω̄` if and only if `ν(v) ∈ bd(Δ)`. -/
  mem_bd_Δ_iff : ∀ v ∈ V(N.G), (graphDrawingVertexSet Γ v ⊆ subBd Δ ↔ v ∈ N.Ω.bar)
  /-- `v ∈ Ω̄₀` if and only if `ν(v) ∈ bd(Δ₀)`. -/
  mem_bd_Δ₀_iff : ∀ v ∈ V(N.G), (graphDrawingVertexSet Γ v ⊆ subBd Δ₀ ↔ v ∈ N.Ω₀.bar)
  /-- Clockwise orientation agreement on `bd(Δ)`. -/
  agrees_Δ : ∃ φ : Circle ≃ₜ subBd Δ,
    IsClockwiseDiscHomeo Δ φ ∧ DrawingAgreesWithOArcHomeo Γ N.Ω (subBd Δ) φ
  /-- `Δ₀` is either empty (when `Ω̄₀ = ∅`) or a closed disc with clockwise orientation agreement. -/
  agrees_Δ₀ : (Δ₀ = ∅ ∧ N.Ω₀.bar = ∅) ∨
    (IsClosedDisc Δ₀ ∧ ∃ φ₀ : Circle ≃ₜ subBd Δ₀,
      IsClockwiseDiscHomeo Δ₀ φ₀ ∧ DrawingAgreesWithOArcHomeo Γ N.Ω₀ (subBd Δ₀) φ₀)


/-! ## Section 11: Coping with Connectivity Failure (pages 67–77) -/

/-- A graph `G` is simple if it has no loops and no parallel edges
(Graph Minors IX, Section 11, page 67). -/
def IsSimpleGraph {α : Type u} {β : Type v} (G : Graph α β) : Prop :=
  (∀ e ∈ E(G), ∀ v : α, ¬ G.IsLink e v v) ∧
    (∀ e₁ ∈ E(G), ∀ e₂ ∈ E(G), ∀ u v : α, G.IsLink e₁ u v → G.IsLink e₂ u v → e₁ = e₂)

end GraphMinor.GM09
