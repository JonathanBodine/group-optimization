module

public import Challenges.DeltaModularIP.Systems
public import Challenges.DeltaModularIP.Optimization

/-!
# Stable sets, readings and signed links
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix
open Circuits (realMat)
open scoped Classical

variable {n m t : ℕ} {E G : Type}

/-- Section 15. A finite sum of terms, each determined by at most ν specified readings.
For a subset the readings are membership bits. Sections 15.4 and 16.1 use other readings. -/
def AritySum {X I A : Type} [AddCommGroup G] (ν : ℕ) (read : I → X → A) (ψ : X → G) : Prop :=
  ∃ (l : ℕ) (f : Fin l → X → G), (∀ x, ψ x = ∑ j, f j x) ∧
    ∀ j, ∃ J : Finset I, J.card ≤ ν ∧
      ∀ x y, (∀ i ∈ J, read i x = read i y) → f j x = f j y

/-- Section 15.2. A cycle is a cyclic list of distinct adjacent vertices.
A list of length two represents just one edge of the simple graph. -/
structure Piece (H : SimpleGraph (Fin n)) where
  length : ℕ
  kind : length = 2 ∨ (3 ≤ length ∧ Odd length)
  vertex : Fin length ↪ Fin n
  edges : ∀ i, H.Adj (vertex i) (vertex (SignedGraph.next i))

/-- Theorem 15.2. No q + 1 odd cycles have pairwise disjoint vertex sets. -/
def OddPackingAtMost (H : SimpleGraph (Fin n)) (q : ℕ) : Prop :=
  ¬ ∃ C : Fin (q + 1) → Piece H, (∀ i, Odd (C i).length) ∧
    Pairwise fun i j ↦ Disjoint (Set.range (C i).vertex) (Set.range (C j).vertex)

/-- Section 15.2. The weight of a vertex set. -/
def weight (w : Fin n → ℤ) (S : Finset (Fin n)) : ℤ := ∑ i ∈ S, w i

/-- Section 15.4. A reading ρ has one or two nonzero coefficients, each ±1. -/
def IsReading (ρ : Fin n → ℤ) : Prop :=
  (∀ i, |ρ i| ≤ 1) ∧ (Function.support ρ).ncard ∈ Set.Icc 1 2

/-- Section 15.4. Each row is a unary or binary reading with coefficients ±1.
The optional lower bound designates a two-sided reading. -/
structure Readings (n m : ℕ) where
  A : Matrix (Fin m) (Fin n) ℤ
  isReading : ∀ i, IsReading (A i)
  upper : Fin m → ℤ
  lower : Fin m → Option ℤ

/-- Theorem 15.4. The real polyhedron of the given reading bounds. -/
def Readings.Q (R : Readings n m) : Set (Fin n → ℝ) :=
  {x | ∀ i, (realMat R.A *ᵥ x) i ≤ R.upper i ∧
    ∀ a, R.lower i = some a → (a : ℝ) ≤ (realMat R.A *ᵥ x) i}

/-- Section 16. An ordered triple of terminals. A missing terminal is zero for
potentials and is an unplaced coordinate for balances. -/
abbrev Placement (n : ℕ) := Fin 3 → Option (Fin n × ℤˣ)

/-- Sections 15.4 and 16. Each source gives its own edge between two vertices.
For a reading the end signs are its coefficients, for a table the second is negated. -/
structure Link (n m t : ℕ) where
  source : Fin m ⊕ Fin t
  u : Fin n
  v : Fin n
  a : ℤˣ
  b : ℤˣ

/-- Sections 15.4 and 16. Ignore unary readings and pairs at the same vertex. -/
def IsLink (A : Matrix (Fin m) (Fin n) ℤ) (y : Fin t → Placement n) (e : Link n m t) : Prop :=
  e.u < e.v ∧ match e.source with
    | .inl i => A i e.u = e.a ∧ A i e.v = e.b
    | .inr j => some (e.u, e.a) ∈ Set.range (y j) ∧ some (e.v, -e.b) ∈ Set.range (y j)

/-- Sections 15.4 and 16. The signed multigraph includes parallel links from
different sources, so oppositely signed digons count. -/
def linkGraph (A : Matrix (Fin m) (Fin n) ℤ) (y : Fin t → Placement n) :
    SignedGraph (Fin n) {e // IsLink A y e} where
  left e := e.val.u
  right e := e.val.v
  ε e := e.val.a
  ε' e := e.val.b

/-- Sections 15.4 and 16, and Theorem 18.2 in Section 18.1. The cycles in a forbidden packing
must all lie in one connected component. Reachability ignores the edge signs. -/
def ComponentPacking {V I : Type} (H : SignedGraph V I) (q : ℕ) : Prop :=
  ∀ v : V, ¬ ∃ C : Fin (q + 1) → H.Cycle,
    (∀ i, (C i).Unbalanced ∧ ∀ j,
      Relation.ReflTransGen (fun u w ↦ ∃ e, H.Joins e u w) v ((C i).vertex j)) ∧
    Pairwise fun i j ↦ Disjoint (Set.range (C i).vertex) (Set.range (C j).vertex)

/-- Theorem 15.4. Only the two-sided readings may occur in the nonlinear terms. -/
def Readings.labels [AddCommGroup G] (R : Readings n m) (ν : ℕ)
    (ψ : (Fin n → ℤ) → G) : Prop :=
  ∃ γ : Fin n → G, AritySum ν
    (fun i : {i // (R.lower i).isSome} ↦ fun x ↦ (R.A *ᵥ x) i) (ψ - IP.evaluate γ)

/-- Section 17. A binary vector has only zeros and ones as entries. -/
def Binary (x : E → ℤ) : Prop := ∀ i, x i = 0 ∨ x i = 1

end GroupOptimization.DeltaModularIP.StableBox
