module

public import Challenges.DeltaModularIP.Defs

/-!
# Signed multigraphs and tables (Sections 3.2, 11 and 12)

Keep edge identities even when both ends coincide with those of another edge.
The units of ℤ are the two possible end signs. Raw endpoint data are also used
during constructions. For Sections 11–12, use `SignedCycles.LooplessGraph` or
supply the equivalent separate hypothesis `SignedCycles.Loopless H`.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

variable {V E I : Type}

/-- Section 3.2, with the bidirected convention of Section 11. An ordering of the
ends lets each edge carry two end signs. The ordinary sign is their negative product. -/
structure SignedGraph (V E : Type) where
  left : E → V
  right : E → V
  ε : E → ℤˣ
  ε' : E → ℤˣ

namespace SignedGraph

variable (H : SignedGraph V E)

/-- Section 3.3. The edge with incidence column ε eᵤ + ε' eᵥ has sign −εε'. -/
def σ (e : E) : ℤˣ := -(H.ε e * H.ε' e)

/-- Section 11.1. The signed incidence matrix with the given end signs. -/
def incidence [DecidableEq V] : Matrix V E ℤ :=
  Matrix.of fun v e ↦ (if v = H.left e then (H.ε e : ℤ) else 0) +
    (if v = H.right e then (H.ε' e : ℤ) else 0)

/-- Section 11.1. A word is a nonempty set of edges with signed degree zero. -/
def Word [DecidableEq V] (F : Finset E) : Prop :=
  F.Nonempty ∧ ∀ v, ∑ e ∈ F, H.incidence v e = 0

/-- Section 11.1. Switching multiplies both end signs by the corresponding
vertex signs. -/
def switch (s : V → ℤˣ) : SignedGraph V E :=
  { H with ε := fun e ↦ s (H.left e) * H.ε e, ε' := fun e ↦ s (H.right e) * H.ε' e }

/-- Section 11.1. The two states over a vertex are mates. -/
def mate (x : V × ℤˣ) : V × ℤˣ := (x.1, -x.2)

/-- Section 11.1. Each edge induces two arcs of the double cover, one in
each physical direction. The edge identity preserves parallel arcs. -/
def CoverArc (e : E) (x y : V × ℤˣ) : Prop :=
  (x = (H.left e, H.ε e) ∧ y = mate (H.right e, H.ε' e)) ∨
  (x = (H.right e, H.ε' e) ∧ y = mate (H.left e, H.ε e))

/-- Section 3.2. An undirected traversal of one edge from u to v. -/
def Joins (e : E) (u v : V) : Prop :=
  (H.left e = u ∧ H.right e = v) ∨ (H.left e = v ∧ H.right e = u)

/-- Section 3.2. The next position of a cyclic enumeration. -/
def next {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Section 3.2. Vertices and edges occur once each in cyclic order. In particular
a two-cycle uses two distinct parallel edges. -/
structure Cycle where
  length : ℕ
  positive : 0 < length
  vertex : Fin length ↪ V
  edge : Fin length ↪ E
  follows : ∀ i, H.Joins (edge i) (vertex i) (vertex (next i))

variable {H}

/-- Section 3.2. A cycle is unbalanced when the product of its signs is negative. -/
def Cycle.Unbalanced (C : H.Cycle) : Prop := ∏ i, H.σ (C.edge i) = -1

/-- Section 11.1. A signed graph is balanced if it has no unbalanced cycle. -/
def Balanced (H : SignedGraph V E) : Prop := ∀ C : H.Cycle, ¬ C.Unbalanced

/-- Theorem B (Approximation by TU blocks coupled through a signed graph) and
Theorem C (Box optimization on TU blocks coupled through a signed graph). No q +
1 unbalanced cycles have pairwise disjoint vertex sets. -/
def PackingAtMost (H : SignedGraph V E) (q : ℕ) : Prop :=
  ¬ ∃ C : Fin (q + 1) → H.Cycle, (∀ i, (C i).Unbalanced) ∧
    Pairwise fun i j ↦ Disjoint (Set.range (C i).vertex) (Set.range (C j).vertex)

/-- Theorem B (Approximation by TU blocks coupled through a signed graph), part
(iii). Tag both vertices and edges by the factor to form a disjoint union. -/
def disjointUnion {V E : I → Type} (H : ∀ i, SignedGraph (V i) (E i)) :
    SignedGraph (Σ i, V i) (Σ i, E i) where
  left e := ⟨e.1, (H e.1).left e.2⟩
  right e := ⟨e.1, (H e.1).right e.2⟩
  ε e := (H e.1).ε e.2
  ε' e := (H e.1).ε' e.2

end SignedGraph

open ResiduePatterns

/-- Section 12.1. Finite entries of a three-terminal table on zero-sum traces.
The table may be empty. A missing trace and label pair has cost +∞. The cost
of each listed pair is rational. -/
structure TraceTable (G : Type) where
  size : ℕ
  entry : Fin size → Ports.Entry G
  valid : ∀ i, (entry i).q ∈ W
  distinct : Function.Injective fun i ↦ ((entry i).q, (entry i).h)

namespace TraceTable

variable {G : Type} (C : TraceTable G)

/-- Section 12.1. Finite cost at a prescribed trace and label. -/
def Offers (ξ : Triple) (a : G) (c : ℚ) : Prop := ∃ i, C.entry i = ⟨ξ, a, c⟩

/-- Section 12.1. The allowed traces Ω. -/
def domain : Finset Triple := Finset.univ.image fun i ↦ (C.entry i).q

/-- Section 12.1. The cheapest cost f at a trace, with +∞ for a missing trace. -/
def cheapest (ξ : Triple) : WithTop ℚ := by
  classical
  exact Finset.univ.inf fun i ↦ if (C.entry i).q = ξ then ↑(C.entry i).c else ⊤

/-- Definition 12.1 (Exchange property). A single conformal list with an individual cost per step
works for every sublist, including the empty sublist. Positions distinguish repeated steps. A
transfer in W bounded by one is zero or a unit transfer. -/
def Exchange [AddCommGroup G] : Prop :=
  ∀ i j, let x := C.entry i
         let y := C.entry j
         ∃ (m : ℕ) (z : Fin m → Triple) (ι : Fin m → G) (c : Fin m → ℚ),
           (∑ l, z l) = y.q - x.q ∧ (∑ l, ι l) = y.h - x.h ∧ (∑ l, c l) = y.c - x.c ∧
           (∀ l, z l ∈ UnitTransferOrZero ∧
             ∀ k, 0 ≤ z l k * (y.q - x.q) k ∧ |z l k| ≤ |(y.q - x.q) k|) ∧
           ∀ J : Finset (Fin m), ∃ cost,
             C.Offers (x.q + ∑ l ∈ J, z l) (x.h + ∑ l ∈ J, ι l) cost ∧
             cost ≤ x.c + ∑ l ∈ J, c l

end TraceTable

namespace SignedCycles

/-- Section 11.1. The signed multigraph has distinct ends on every edge. -/
def Loopless (H : SignedGraph V E) : Prop := ∀ e, H.left e ≠ H.right e

/-- Sections 11–12. The loopless signed multigraph, retaining every edge identity. -/
abbrev LooplessGraph (V E : Type) := {H : SignedGraph V E // Loopless H}

/-- Section 11.1. Cycles in the paper's domain may have two parallel edges. -/
abbrev LooplessGraph.Cycle (H : LooplessGraph V E) := H.val.Cycle

/-- Section 11.1. A word uses the incidence matrix of a loopless signed graph. -/
abbrev LooplessGraph.Word [DecidableEq V] (H : LooplessGraph V E) := H.val.Word

/-- Appendix J.1. The two states over each vertex carry the two end signs. -/
abbrev State (V : Type) := V × ℤˣ

/-- Section 12.1. A nonzero transfer in the zero-sum lattice with entries of
absolute value at most one is precisely eᵢ − eₖ for distinct i and k. -/
def Transfer (z : Triple) : Prop := z ∈ UnitTransferOrZero ∧ z ≠ 0

end SignedCycles

end GroupOptimization.DeltaModularIP
