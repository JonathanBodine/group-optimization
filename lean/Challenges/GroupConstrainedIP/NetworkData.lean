module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer
public import Challenges.GroupConstrainedIP.GainGraphs

/-!
# Arc-labelled networks with displayed costs and a prescribed gain
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace NetworkOpt

open GainGraphs

/-- The finite directed multigraph of Section 3.2 and Corollary 9.6 has n vertices
and e labelled arcs, numbered separately. -/
abbrev Digraph (G : Type*) (n e : ℕ) := GainMultidigraph (Fin n) (Fin e) G

/-- Section 3.2, Theorem 8.1 and Corollary 9.6 give a rational cost for each labelled arc. -/
structure PricedGraph (G : Type*) (n e : ℕ) where
  D : Digraph G n e
  price : IP.Fractions e

/-- The cycle packing problem of Corollary 9.6 also prescribes a gain. -/
structure Packing (G : Type*) (n e : ℕ) extends PricedGraph G n e where
  target : G

end NetworkOpt

namespace GroupSFM.Machine

open NetworkOpt

namespace Value

variable {G : Type*} [AddCommGroup G] {l r e m : ℕ} (g : Fin m ≃ G)

/-- Theorem 8.1 and Corollary 9.6 list endpoint arrays, costs, the group and labels.
The two endpoint ranges can differ for bipartite graphs. -/
def edgeData (a : Fin e → Fin l) (b : Fin e → Fin r) (c : IP.Fractions e)
    (w : Fin e → G) :=
  pair (.pair (.vec e fun i ↦ .idx (a i)) (.vec e fun i ↦ .idx (b i)))
    (.pair (.fractions c) (.pair (.fixedTable g) (.labels g w)))

/-- The vertex count in Theorem 8.1 and Corollary 9.6 includes isolated vertices. -/
def pricedGraph {n : ℕ} (P : PricedGraph G n e) :=
  pair (.idx n) (.edgeData g P.D.tail P.D.head P.price P.D.gain)

/-- Corollary 9.6 appends the required packing gain to the labelled graph with costs. -/
def packInput {n : ℕ} (P : Packing G n e) :=
  pair (.pricedGraph g P.toPricedGraph) (.groupIndex g P.target)

end Value

end GroupSFM.Machine

namespace Toll

open GainGraphs

universe u v w

variable {V : Type u} {E : Type v} {G : Type w} {D : GainMultidigraph V E G}

/-- Theorem 8.1 counts the arcs used by every cycle of the packing. -/
def uses (P : CyclePacking D) : List E := P.cycles.flatMap fun C ↦ C.arcs

end Toll

end GroupOptimization
