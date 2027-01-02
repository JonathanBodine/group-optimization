-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Paths
public import GraphMinor.HP25.EdgeFaces

/-!
# Proposition 2.3: wheels and fans

Humeau and Pous, arXiv:2505.16431v2, Proposition 2.3 (page 6): "Let $x$ be a vertex in a rib $R$
with frame $C$. The subgraph of $R$ induced by $x$ and $N_R(x)$ is:
- a wheel graph when $x$ is not in $C$, or
- a fan graph when $x$ is in $C$."

A wheel is a cycle plus a vertex adjacent to all its vertices, and a fan is a path plus such a
vertex. Since `x` is adjacent to all of `N_R(x)`, the statement is about the graph on `N_R(x)`: it
is a cycle (`IsRibOn.wheel`) or a path between the two neighbours of `x` on `C` (`IsRibOn.fan`). We
state "the graph on `N_R(x)` is the walk `p`" as: the vertices of `p` are the neighbours of `x`,
and two neighbours of `x` are adjacent exactly when they are consecutive on `p`.

The proof in the paper (page 7): "Each consecutive pair of edges bounds a common face ... Either all
such faces are inner, meaning are triangles, and $H$ is a wheel graph ..., or some of these faces are
the outer face. The outer face being bounded by a cycle $C$, at most two edges incident to $x$ may
bound the outer face. In this case $x$ is in $C$ and $H$ is a fan graph."

We follow it without the cyclic order of the edges at `x`. The link graph of `x` has an edge `ab`
when `xab` is a triangle. A neighbour `a` of `x` has two neighbours in the link graph, or one when
`xa` is an edge of the frame: the triangles at `xa` are the bounded faces at `xa`
(`IsRibEmbedding.common_neighbours`). The link graph is connected (`IsRibEmbedding.link_closed`).
So it is a cycle when `x` is not on `C`. When `x` is on `C`, adding the edge between the two
neighbours `d`, `d'` of `x` on `C` gives a cycle through `dd'`, so `d` and `d'` are joined in the
link graph, and the link graph is a path from `d` to `d'`.
-/

public section

namespace GraphMinor.HP25

open SimpleGraph Set Surface PlaneEmbedding

variable {V : Type*} {G : SimpleGraph V} {R : Set V} {C : List V}

/-! ### The two neighbours of a vertex on a cycle -/

theorem isCycleEdge_rotate (C : List V) (k : ℕ) (x a : V) :
    IsCycleEdge (C.rotate k) x a ↔ IsCycleEdge C x a := by
  unfold IsCycleEdge
  rw [zip_rotate_rotate]
  simp only [List.mem_rotate]

/-! ### The link graph -/


end GraphMinor.HP25
