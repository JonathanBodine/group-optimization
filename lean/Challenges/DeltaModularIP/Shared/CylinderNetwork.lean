module

public import Challenges.DeltaModularIP.Shared.BoundarySystems

/-! # The split network and residual heights (Appendix D.22) -/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.BinaryCharts

open Function Matrix Module
open scoped Classical

/-- Lemma 9.8. The split network has d outer vertices and n listed cycles.
Here d is the paper's count of outer vertices. In `InAnnulus` and `residualHeights`
that count is written as d + 1 to index a nonempty circular list. -/
structure CylinderNetwork (U E : Type) (d n : ℕ) where
  G : Disk.Graph U E
  /-- The specified starting vertices o₁, …, o_d in circular order. -/
  outer : Fin d → U
  /-- All vertices on the inner circle, each with its own arc to the sink. -/
  inner : Set U
  /-- The listed cycles K₁, …, Kₙ in order from the outer circle to the inner one. -/
  cycles : Fin n → Disk.Cycle G

namespace CylinderNetwork

open PlaneWall (Sphere)

variable {U E : Type} {d n : ℕ}

/-- Lemma 9.8. Here t counts rings as in the paper. For `Disk.crossing L D₁ D₂ o r` the
ring count is r + 1, so use `A.InAnnulus (r + 1)`. With d + 1 outer vertices, each ring
requires d + 3 listed cycles.

`Disk.crossing` asks for the existence of enough cycles. Here all n cycles in `A.cycles`
determine traversal costs, including any cycles beyond the required minimum. -/
def InAnnulus (A : CylinderNetwork U E (d + 1) n) (t : ℕ) : Prop :=
  3 ≤ d + 1 ∧ 1 ≤ t ∧ (d + 1 + 2) * t ≤ n ∧
  ∃ (L : Disk.Drawing A.G) (D₁ D₂ : Set Sphere) (P : Fin (d + 1) → Disk.Path A.G),
    Disk.inAnnulus L D₁ D₂ ∧ Disk.Circular (frontier D₁) (L.atV ∘ A.outer) ∧
    A.inner = L.atV ⁻¹' frontier D₂ ∧ Disk.disjointPaths A.outer A.inner P ∧
    Disk.nestedCycleFamily L D₁ D₂ A.cycles

variable (A : CylinderNetwork U E d n)

/-- Lemma 9.8. The terminals `.inl false` and `.inl true` are the source and sink.
The split nodes `.inr (q, false)` and `.inr (q, true)` are q⁻ and q⁺ respectively. -/
abbrev Node (U : Type) := Bool ⊕ U × Bool

/-- Lemma 9.8. A traversal records the edge e and ordered ends q, q' as (e, q, q').
This distinguishes parallel edges and gives a loop just one traversal. -/
abbrev Traversal := {a : E × U × U // A.G.joins a.1 a.2.1 a.2.2}

/-- Lemma 9.8. In this right-associated sum, `.inl i` goes from the source to oᵢ⁻
and `.inr (.inl q)` goes from q⁺ to the sink. Two `.inr` tags leave the choice
between a split arc (`.inl`) and a traversal arc (`.inr`). -/
abbrev Arc := Fin d ⊕ ↥A.inner ⊕ U ⊕ A.Traversal

/-- Lemma 9.8. The split arc from q⁻ to q⁺. -/
def split (q : U) : A.Arc := .inr (.inr (.inl q))

/-- Lemma 9.8. The traversal arc from q⁺ to q'⁻ for the ordered edge (e, q, q'). -/
def traverse (a : A.Traversal) : A.Arc := .inr (.inr (.inr a))

/-- Lemma 9.8. The starting node of a source, sink, split or traversal arc. -/
def tail : A.Arc → Node U
  | .inl _ => .inl false
  | .inr (.inl q) => .inr (q.val, true)
  | .inr (.inr (.inl q)) => .inr (q, false)
  | .inr (.inr (.inr a)) => .inr (a.val.2.1, true)

/-- Lemma 9.8. The ending node of each of the four kinds of arc. -/
def head : A.Arc → Node U
  | .inl i => .inr (A.outer i, false)
  | .inr (.inl _) => .inl true
  | .inr (.inr (.inl q)) => .inr (q, true)
  | .inr (.inr (.inr a)) => .inr (a.val.2.2, false)

/-- Lemma 9.8. Traversal capacity is one more than the number d of outer vertices.
All other arcs have unit capacity. -/
def capacity : A.Arc → ℕ
  | .inr (.inr (.inr _)) => d + 1
  | _ => 1

/-- Lemma 9.8. The edge e occurs on one of the listed cycles Kⱼ. -/
def Listed (e : E) : Prop := ∃ j, e ∈ Set.range (A.cycles j).e

/-- Lemma 9.8. Traversing an edge off the listed cycles costs one. All other arcs
cost zero. In a traversal `a.val.1` selects the edge from its ordered triple. -/
def cost : A.Arc → ℤ
  | .inr (.inr (.inr a)) => if A.Listed a.val.1 then 0 else 1
  | _ => 0

variable [Fintype U] [Fintype E]

/-- Lemma 9.8. An integral flow of value d. The balance equation includes both terminals. -/
def Feasible (f : A.Arc → ℕ) : Prop :=
  (∀ a, f a ≤ A.capacity a) ∧ ∀ x : Node U,
    (∑ a, if A.tail a = x then f a else 0) + (if x = .inl true then d else 0) =
    (∑ a, if A.head a = x then f a else 0) + (if x = .inl false then d else 0)

/-- Lemma 9.8. First minimize cost, breaking ties by the total flow on all arcs. -/
def Optimal (f : A.Arc → ℕ) : Prop :=
  let price := fun g : A.Arc → ℕ ↦ ∑ a, (g a : ℤ) * A.cost a
  A.Feasible f ∧ ∀ g, A.Feasible g →
    price f ≤ price g ∧ (price f = price g → (∑ a, f a) ≤ ∑ a, g a)

/-- Lemma 9.8. Residual walks start with a free arc from the extra node to any node.
Forward steps need spare capacity and backward steps undo positive flow. -/
inductive WalkCost (f : A.Arc → ℕ) : Node U → ℤ → Prop where
  | start (x) : WalkCost f x 0
  | forward {z} (a : A.Arc) : WalkCost f (A.tail a) z → f a < A.capacity a →
      WalkCost f (A.head a) (z + A.cost a)
  | backward {z} (a : A.Arc) : WalkCost f (A.head a) z → 0 < f a →
      WalkCost f (A.tail a) (z - A.cost a)

/-- Lemma 9.8. Each height is the attained minimum of the residual walk costs. -/
def Heights (f : A.Arc → ℕ) (h : Node U → ℤ) : Prop :=
  ∀ x, IsLeast {z | A.WalkCost f x z} (h x)

end CylinderNetwork

end GroupOptimization.DeltaModularIP.BinaryCharts
