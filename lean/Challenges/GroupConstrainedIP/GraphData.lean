module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.IntegerData

/-!
# Directed multigraphs, undirected connectivity and net outflows
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

/-- The directed multigraph of Theorem 1.3 and Section 3.2. Each arc has its own index
in E, so parallel arcs are distinct. Only the problems that require it exclude loops. -/
structure ArcEndpoints (V E : Type*) where
  tail : E → V
  head : E → V

/-- The graph nodes of Theorem 5.1 and both problems of Section 3.2 exclude loops. -/
def ArcEndpoints.Loopless {V E : Type*} (D : ArcEndpoints V E) : Prop :=
  ∀ i, D.tail i ≠ D.head i

/-- Theorems 5.1 and 6.1. Forget orientation and parallel copies for connectivity.
Mathlib's connectedness requires a vertex and undirected reachability for every pair. -/
def ArcEndpoints.Connected {V E : Type*} (D : ArcEndpoints V E) : Prop :=
  (SimpleGraph.fromRel fun u v ↦ ∃ i, D.tail i = u ∧ D.head i = v).Connected

namespace GroupConstrainedIP

/-- In the flow problem of Theorem 9.1, each occurrence of a terminal contributes to ∂ⱼq,
even for coincident vertices. -/
def contribution {n e : ℕ} (v : Fin e → Fin n) (x : Fin e → ℤ) : Fin n → ℤ :=
  fun u ↦ ∑ i, if v i = u then x i else 0

end GroupConstrainedIP

/-- Net outflow ∂x in Theorem 9.1 and Corollary 9.6 sums tails and subtracts heads. -/
def ArcEndpoints.outflow {n e : ℕ} (D : ArcEndpoints (Fin n) (Fin e)) (x : Fin e → ℤ) :=
  GroupConstrainedIP.contribution D.tail x - GroupConstrainedIP.contribution D.head x

end GroupOptimization
