module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.GraphData
public import Challenges.GroupConstrainedIP.MinorHeight

/-!
# The graph and matrix displays at a node
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace Polyhedra

variable {v e : ℕ}

/-- Theorem 5.1 numbers the vertices and arcs of each node's graph separately. -/
abbrev Digraph (v e : ℕ) := ArcEndpoints (Fin v) (Fin e)

/-- Each column in Theorem 5.1 has a positive head and negative tail. -/
def Digraph.incidence (G : Digraph v e) : Mat ℤ v e :=
  fun i j ↦ (if G.head j = i then 1 else 0) - (if G.tail j = i then 1 else 0)

end Polyhedra

namespace StarRefinement

variable {v e : ℕ}

/-- The directed multigraph at a circulation or tension node of Theorem 5.1. -/
abbrev Graph := Polyhedra.Digraph

/-- Theorem 5.1 displays a circulation graph, a tension graph or an explicit matrix. -/
inductive Display (e : ℕ) where
  | graphic (v : ℕ) (G : Graph v e)
  | cographic (v : ℕ) (H : Graph v e)
  | matrix (r : ℕ) (A : Polyhedra.Mat ℤ r e)

/-- The three arcs of Theorem 5.1 visit three distinct vertices in cyclic order. -/
def DirectedTriangle (G : Graph v e) (S : Set (Fin e)) : Prop :=
  S.ncard = 3 ∧ ∃ f : Fin 3 ↪ Fin v, ∀ j, ∃ i ∈ S, G.tail i = f j ∧ G.head i = f (j + 1)

end StarRefinement

end GroupOptimization
