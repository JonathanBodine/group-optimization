module

public import GroupOptimization.WallBridge.Majority
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# Paths and cycles of well-linked sets

Paper II, Appendix C. Each cluster is an arbitrary subgraph of the
ambient digraph, with its actual vertex set and a spanning adjacency
relation. The relation is empty away from those vertices. In particular
an ambient arc with two ends in the cluster need not be available.
-/

namespace GroupOptimization.WallBridge

open DirectedPaths Finset

variable {V : Type*} [DecidableEq V] {D H : Digraph V}
    {p w r : ℕ}

/-- A width-w cluster and its disjoint input and output sets. -/
public structure VertexCluster (D : Digraph V) (w : ℕ) where
  nodes : Set V
  graph : Digraph V
  sub : ∀ ⦃x y⦄, graph.Adj x y → x ∈ nodes ∧ y ∈ nodes ∧ D.Adj x y
  inputs : Finset V
  outputs : Finset V
  incoming : ∀ v ∈ inputs, v ∈ nodes
  outgoing : ∀ v ∈ outputs, v ∈ nodes
  apart : Disjoint inputs outputs
  left : inputs.card = w
  right : outputs.card = w
  linked : ∀ I O : Finset V, I ⊆ inputs → O ⊆ outputs → I.card = O.card →
    ∃ L : Linkage graph I.card, L.starts = I ∧ L.ends = O

@[expose] public def after (i : Fin p) : Fin p :=
  ⟨(i.val+1)%p,Nat.mod_lt _ i.pos⟩

/-- A path uses the consecutive links. A cycle uses the closing
link as well. Every link is disjoint from all the others and every
link interior misses every cluster. -/
public structure Pattern (D : Digraph V) (w p : ℕ) (cycle : Bool) where
  cluster : Fin p → VertexCluster D w
  distinct : Pairwise fun i j ↦ Disjoint (cluster i).nodes (cluster j).nodes
  link : ∀ i : Fin p, cycle = true ∨ i.val + 1 < p → Linkage D w
  from_out : ∀ i h, (link i h).starts = (cluster i).outputs
  to_in : ∀ i h, (link i h).ends = (cluster (after i)).inputs
  avoids : ∀ i h a j v, v ∈ ((link i h).paths a).verts.tail.dropLast → v ∉ (cluster j).nodes
  separate : ∀ i h j h', i ≠ j → ∀ v, (link i h).UsesVertex v → ¬ (link j h').UsesVertex v

public abbrev Chain (D : Digraph V) (w p : ℕ) := Pattern D w p false
public abbrev VertexCycle (D : Digraph V) (w p : ℕ) := Pattern D w p true

/-- Exact union of the cluster subgraphs and the connecting linkages. -/
@[expose] public def Pattern.graph {b : Bool} (P : Pattern D w p b) : Digraph V :=
  ⟨fun x y ↦ (∃ i, (P.cluster i).graph.Adj x y) ∨
    ∃ i h, (P.link i h).arcGraph.Adj x y⟩

/-- The arbitrary return linkage may intersect every part of the path. -/
@[expose] public def Returns (P : Chain D w p) (hp : 0 < p) (R : Linkage D r) : Prop :=
  R.starts ⊆ (P.cluster ⟨p-1,by omega⟩).outputs ∧
    R.ends ⊆ (P.cluster ⟨0,hp⟩).inputs

omit [DecidableEq V] in
public theorem arcs (L : Linkage D r) : L.arcGraph ≤ D := FenceTraversals.arcs_le L

public theorem Pattern.sub {b : Bool} (P : Pattern D w p b) : P.graph ≤ D := by
  rintro x y (⟨i,h⟩|⟨i,h,e⟩)
  · exact ((P.cluster i).sub h).2.2
  exact arcs _ e

public theorem transport (L : Linkage D r) (h : L.arcGraph ≤ H) :
    ∃ U : Linkage H r, U.starts = L.starts ∧ U.ends = L.ends :=
  ⟨FenceTraversals.castLink L h,rfl,rfl⟩

end GroupOptimization.WallBridge
