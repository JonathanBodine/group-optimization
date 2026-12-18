module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.NetworkData

/-!
# Corollary 9.6. Flows, cycle packings, and matchings
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace Graphic.Packed

open GainGraphs Toll

variable {V E G : Type*} {D : GainMultidigraph V E G} [DecidableEq E] (Z : CyclePacking D)

/-- In Corollary 9.6 an arc mask describes all cycles of a packing. -/
def selected := (uses Z).toFinset

end Graphic.Packed

namespace NetworkOpt

open Graphic GainGraphs
open IP (evaluate)

/-- The flow problem of Corollary 9.6 has finite integral bounds and prescribed balances. -/
structure Flow (G : Type*) (n e : ℕ) extends PricedGraph G n e where
  lo : Fin e → ℤ
  hi : Fin e → ℤ
  balance : Fin n → ℤ
  target : G

namespace Flow

variable {G : Type*} {n e : ℕ} (P : Flow G n e)

/-- The linear arc cost of a flow in Corollary 9.6. -/
def cost := evaluate P.price.val

end Flow

namespace Packing

variable {G : Type*} {n e : ℕ} (P : Packing G n e)

/-- The cost of all selected arcs in the packing in Corollary 9.6. -/
def cost (S : Finset (Fin e)) := ∑ i ∈ S, P.price.val i

variable [AddCommGroup G]

/-- In Corollary 9.6 the selected arcs must form a packing of the prescribed gain. -/
def Feasible (S : Finset (Fin e)) :=
  ∃ Z : CyclePacking P.D, Packed.selected Z = S ∧ Z.totalGain = P.target

end Packing

/-- Corollary 9.6 numbers the two vertex classes separately and labels each indexed edge. -/
structure Bipartite (G : Type*) (l r e : ℕ) where
  first : Fin e → Fin l
  second : Fin e → Fin r
  price : IP.Fractions e
  gain : Fin e → G
  target : G

namespace Bipartite

variable {G : Type*} {l r e : ℕ} (P : Bipartite G l r e)

/-- Corollary 9.6 requires exactly one selected edge at each vertex on both sides. -/
def Perfect (S : Finset (Fin e)) :=
  (∀ v, ∃! i, i ∈ S ∧ P.first i = v) ∧
  (∀ v, ∃! i, i ∈ S ∧ P.second i = v)

/-- The matching cost in Corollary 9.6 sums all selected edge costs. -/
def cost (S : Finset (Fin e)) := ∑ i ∈ S, P.price.val i

variable [AddCommGroup G]

/-- A perfect matching of the prescribed total label in Corollary 9.6. -/
def Feasible (S : Finset (Fin e)) := P.Perfect S ∧ ∑ i ∈ S, P.gain i = P.target

end Bipartite

end NetworkOpt

namespace GroupSFM.Machine

open NetworkOpt

namespace Value

variable {G : Type*} [AddCommGroup G] {n e m : ℕ} (g : Fin m ≃ G)

/-- The balance vector, bounds and arc data of Corollary 9.6. -/
def boundedFlow (P : Flow G n e) :=
  pair (.integerVector P.balance) (.pair (.pair (.integerVector P.lo) (.integerVector P.hi))
    (.pair (.edgeData g P.D.tail P.D.head P.price P.D.gain) (.groupIndex g P.target)))

end Value

/-- The two vertex counts and indexed edges of Corollary 9.6. -/
def Value.perfectInput {G : Type*} [AddCommGroup G] {m l r e : ℕ}
    (g : Fin m ≃ G) (P : Bipartite G l r e) :=
  pair (.pair (.idx l) (.idx r))
    (.pair (.edgeData g P.first P.second P.price P.gain) (.groupIndex g P.target))

end GroupSFM.Machine

namespace GroupConstrainedIP

open NetworkOpt GroupSFM.Machine

/-- A feasible integral flow of the prescribed label in Corollary 9.6. -/
def BoundedFlow {G : Type} [AddCommGroup G] {n e : ℕ} (P : Flow G n e)
    (x : Fin e → ℤ) : Prop :=
  P.D.outflow x = P.balance ∧
  (∀ i, P.lo i ≤ x i ∧ x i ≤ P.hi i) ∧ IP.evaluate P.D.gain x = P.target

/-- A false bit with dummy false payload reports infeasibility in Corollary 9.6. A true bit
supplies a minimizer and an ignored auxiliary field. -/
def SolvesNetwork {X : Type} (enc : X → Value) (ok : X → Prop) (price : X → ℚ)
    (p : ICode) (c d N : ℕ) (input : Value) : Prop :=
  Runs p c d N input fun out ↦
    ((out = .pair (.bit false) (.bit false) ∧ ∀ x, ¬ ok x) ∨
     ∃ x aux, out = .pair (.bit true) (.pair (enc x) aux) ∧ ok x ∧
       ∀ y, ok y → price x ≤ price y)

/-- Corollary 9.6 (Flows, cycle packings, and matchings).
For fixed G, minimize a rational cost with a prescribed total label in deterministic strongly
polynomial time for integral flows with finite bounds, directed cycle packings and bipartite
perfect matchings. -/
theorem flowsCyclePackingsAndMatchings :
    (∃ flow : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ c d : ℕ, ∀ {n e : ℕ} (g : Fin (Fintype.card G) ≃ G) (P : Flow G n e),
        SolvesNetwork Value.integerVector (BoundedFlow P) P.cost flow c d (n + e)
          (.boundedFlow g P)) ∧
    (∃ pack : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ c d : ℕ, ∀ {n e : ℕ} (g : Fin (Fintype.card G) ≃ G) (P : Packing G n e),
        SolvesNetwork Value.mask P.Feasible P.cost pack c d (n + e) (.packInput g P)) ∧
    (∃ matchings : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ c d : ℕ, ∀ {l r e : ℕ} (g : Fin (Fintype.card G) ≃ G) (P : Bipartite G l r e),
        SolvesNetwork Value.mask P.Feasible P.cost matchings c d (l + r + e)
          (.perfectInput g P)) := by
  sorry

end GroupConstrainedIP

end GroupOptimization
