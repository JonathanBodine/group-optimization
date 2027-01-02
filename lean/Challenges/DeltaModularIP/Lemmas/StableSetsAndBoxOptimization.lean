module

public import Challenges.DeltaModularIP.Systems
public import Challenges.DeltaModularIP.Optimization
public import Challenges.DeltaModularIP.Approximation
public import Challenges.GroupConstrainedIP.TreeMarkers
public import Challenges.DeltaModularIP.Shared.SumTrees
public import Challenges.DeltaModularIP.Shared.StableSets
public import Challenges.DeltaModularIP.Shared.Tests
public import Challenges.DeltaModularIP.Shared.RootInequalities
public import Challenges.DeltaModularIP.Shared.Slices

/-!
# Stable sets, potentials, splitting and box optimization (Corollary 1.4 and Sections 15–18)

Indices in algorithm inputs run from zero. Lists of solutions are explicit vectors.
A bound on a list is uniform in all the label queries it serves. In particular, a
listing program sees neither the group nor the query.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

/-! ## 15.1–15.2. Blocking and stable sets with packing certificates -/

/-- Lemma 15.1 (Blocking positive sets by few elements). Let 𝔉 be supermodular on a
ring family containing ∅, with 𝔉 ∅ = 0. The label ψ is a sum of terms, each reading
at most ν membership bits, in an abelian group of order at most g. If every member X
with 𝔉 X > 0 has ψ X ≠ ψ ∅, a set of size bounded in terms of g and ν meets them all.
The label ψ ∅ may be nonzero. If every nonempty subset of E has label different
from ψ ∅, the same bound applies to |E|. -/
theorem blockingPositiveSets (g ν : ℕ) (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ c : ℕ, ∀ {E G : Type} [Fintype E] [AddCommGroup G] [Fintype G],
      Fintype.card G ≤ g → ∀ ψ : Finset E → G, AritySum ν (fun e X ↦ e ∈ X) ψ →
      BlocksPositiveSets ψ c ∧
      ((∀ X : Finset E, X.Nonempty → ψ X ≠ ψ ∅) → Fintype.card E ≤ c) := by
  sorry

/-- Section 15.2. A stable set attaining α_w(H). -/
def MaximumStable (H : SimpleGraph (Fin n)) (w : Fin n → ℤ) (S : Finset (Fin n)) : Prop :=
  H.IsIndepSet ↑S ∧ ∀ X : Finset (Fin n), H.IsIndepSet ↑X → weight w X ≤ weight w S

/-- Theorem 15.2. The edge masses are given as a symmetric array with zeros off edges.
The vertex weights are positive and the incident masses sum to them. -/
def Saturates (H : SimpleGraph (Fin n)) (w : Fin n → ℤ) (ω : Fin n → IP.Fractions n) : Prop :=
  (∀ i j, 0 ≤ (ω i).val j ∧ (ω i).val j = (ω j).val i ∧
    (¬ H.Adj i j → (ω i).val j = 0)) ∧ ∀ i, 0 < w i ∧ ∑ j, (ω i).val j = (w i : ℚ)

/-- Equations (15.1) and (15.2). List the edges and odd cycles with coefficients.
Repeated sets can be combined by summing their coefficients. -/
structure Packing (H : SimpleGraph (Fin n)) (K : Type) where
  size : ℕ
  piece : Fin size → Piece H
  coeff : Fin size → K

variable {H : SimpleGraph (Fin n)} {K : Type} [Ring K]

/-- Equation (15.2). The nonnegative coefficients give total charge wᵢ at each vertex. -/
def Packing.Feasible [LE K] (P : Packing H K) (w : Fin n → ℤ) : Prop :=
  (∀ j, 0 ≤ P.coeff j) ∧
    ∀ i, (∑ j, if i ∈ Set.range (P.piece j).vertex then P.coeff j else 0) = (w i : K)

/-- Equations (15.1) and (15.2). Only the odd cycles contribute to the objective. -/
def Packing.total (P : Packing H K) : K :=
  ∑ j, if Odd (P.piece j).length then P.coeff j else 0

/-- Equation (15.2). Supremum of the odd-cycle mass over all feasible real packings of H. -/
def θ (H : SimpleGraph (Fin n)) (w : Fin n → ℤ) : ℝ :=
  sSup {a | ∃ P : Packing H ℝ, P.Feasible w ∧ P.total = a}

/-- Theorem 15.2. The same sparse packing must maximize odd-cycle mass and certify (15.1). -/
def Certificate (q : ℕ) (w : Fin n → ℤ) (S : Finset (Fin n)) (P : Packing H ℚ) : Prop :=
  P.Feasible w ∧ P.size ≤ n ∧ (P.total : ℝ) = θ H w ∧
    (∑ i, (w i : ℚ)) - 2 * weight w S ≤ 16 * q * P.total

/-- Theorems 15.2 and 15.3. The adjacency matrix and the integral vertex weights. -/
def graphInput (H : SimpleGraph (Fin n)) (w : Fin n → ℤ) : Value :=
  .pair (.vec n fun i ↦ .vec n fun j ↦ .bit (decide (H.Adj i j))) (.integerVector w)

/-- Theorem 15.2. Each piece lists its vertices in cyclic order. The parallel vector
of rational coefficients is given by numerators and positive denominators. -/
def Packing.Output (P : Packing H ℚ) (out : Value) : Prop :=
  ∃ a : IP.Fractions P.size, a.val = P.coeff ∧
    out = .pair (.vec P.size fun j ↦
      .vec (P.piece j).length fun i ↦ .idx ((P.piece j).vertex i).val) (.fractions a)

/-- Theorem 15.2 (Stable sets with a packing certificate). If the graph has at most q
vertex-disjoint odd cycles, compute a maximum-weight stable set in strongly polynomial time.
Without masses the input tag and dummy payload are both false and the output is the set mask.
A true tag carries masses saturating positive weights. The output pairs the set mask with
a sparse rational packing of H itself maximizing odd-cycle mass and satisfying (15.1). -/
theorem stableSetsWithPackingCertificate (q : ℕ) (hq : 1 ≤ q) :
    ∃ (program : Program) (d e : ℕ), ∀ {n : ℕ} (H : SimpleGraph (Fin n)) (w : Fin n → ℤ),
      OddPackingAtMost H q →
      (StrongRun program d e n (.pair (graphInput H w) (.pair (.bit false) (.bit false)))
        fun out ↦ ∃ S, out = .mask S ∧ MaximumStable H w S) ∧
      ∀ ω, Saturates H w ω →
        StrongRun program d e n
          (.pair (graphInput H w) (.pair (.bit true) (.vec n fun i ↦ .fractions (ω i))))
          fun out ↦ ∃ S, ∃ P : Packing H ℚ, ∃ a, out = .pair (.mask S) a ∧ MaximumStable H w S ∧
            P.Output a ∧ Certificate q w S P := by
  sorry

/-- Equation (15.1) (Packing certificate). Under the extra hypotheses of Theorem 15.2
every optimum S admits a packing on at most |V(H)| edges and odd cycles in total.
It attains the maximum odd-cycle mass θ and satisfies w(V(H)) − 2w(S) ≤ 16qθ. -/
theorem packingCertificate {n : ℕ} (q : ℕ) (hq : 1 ≤ q) (H : SimpleGraph (Fin n))
    (w : Fin n → ℤ) (ω : Fin n → IP.Fractions n) (S : Finset (Fin n))
    (hH : OddPackingAtMost H q) (hω : Saturates H w ω) (hS : MaximumStable H w S) :
    ∃ P : Packing H ℚ, Certificate q w S P := by
  sorry

/-- Equation (15.2) (Odd-cycle packing linear program). For any finite simple graph
with positive weights saturated by edge masses ω, a feasible real packing attains
the maximum odd-cycle mass θ, regardless of the number of disjoint odd cycles. -/
theorem oddCyclePackingLP {n : ℕ} (H : SimpleGraph (Fin n)) (w : Fin n → ℤ)
    (ω : Fin n → IP.Fractions n) (hω : Saturates H w ω) :
    IsGreatest {a | ∃ P : Packing H ℝ, P.Feasible w ∧ P.total = a} (θ H w) := by
  sorry

/-- Claim 15.A (Gap bound by carving). In the proof of Theorem 15.2, w is positive
and saturated by ω, S has weight α_w(H), and θ is the optimum in (15.2).
The gap is at most 16q₁θ when the odd-cycle packing number is at most q₁. -/
theorem stableSetGap {n : ℕ} (q₁ : ℕ) (H : SimpleGraph (Fin n)) (w : Fin n → ℤ)
    (ω : Fin n → IP.Fractions n) (S : Finset (Fin n)) (hH : OddPackingAtMost H q₁)
    (hω : Saturates H w ω) (hS : MaximumStable H w S) :
    (∑ i, (w i : ℝ)) - 2 * weight w S ≤ 16 * q₁ * θ H w := by
  sorry

/-! ## 15.3. Simultaneous lists of stable sets -/

/-- Theorem 15.3. For every attainable label, some listed point with that label
matches or exceeds the profit of every feasible point with that label.
The calling theorem separately requires every listed point to be feasible. -/
def ListsMaxima {X : Type} {A : Type} [Preorder A] (xs : List X) (feasible : X → Prop)
    (p : X → A) (ψ : X → G) : Prop :=
  ∀ r, (∃ x, feasible x ∧ ψ x = r) →
    ∃ x ∈ xs, ψ x = r ∧ ∀ y, feasible y → ψ y = r → p y ≤ p x

/-- Theorem 15.3. A term given by its vertex indices and its value on each bit pattern. -/
structure Term (n : ℕ) (G : Type) where
  arity : ℕ
  vertex : Fin arity ↪ Fin n
  value : Finset (Fin arity) → G

/-- Theorem 15.3. Read the bits of X at the specified vertices. -/
def Term.eval (f : Term n G) (X : Finset (Fin n)) : G :=
  f.value (Finset.univ.filter fun i ↦ f.vertex i ∈ X)

/-- Theorem 15.3. Pattern i uses bit j for the j-th specified vertex. -/
def Term.input (e : Fin m ≃ G) (f : Term n G) : Value :=
  .pair (.vec f.arity fun i ↦ .idx (f.vertex i).val)
    (.vec (2 ^ f.arity) fun i ↦
      .groupIndex e (f.value (Finset.univ.filter fun j ↦ i.val.testBit j.val)))

/-- Theorem 15.3, particular case. `Value.selection` pairs a tag with a vertex mask.
A true tag gives an optimal stable set of the required label, possibly the empty set.
A false tag with the all-zero mask reports infeasibility. -/
def StableReply (H : SimpleGraph (Fin n)) (p : Fin n → ℤ) (ψ : Finset (Fin n) → G)
    (r : G) (out : Value) : Prop :=
  let feasible := fun X : Finset (Fin n) ↦ H.IsIndepSet ↑X ∧ ψ X = r
  (out = Value.selection (n := n) none ∧ ∀ X, ¬ feasible X) ∨
    ∃ X, out = .selection (some X) ∧ feasible X ∧ ∀ Y, feasible Y → weight p Y ≤ weight p X

/-- Theorem 15.3 (Simultaneous lists of stable sets). For a graph with at most q vertex-disjoint
odd cycles, a single list contains a profit maximizer for each attainable value of every
allowed label. Listing and solving an explicit query both take strongly polynomial time.
The query gives the addition table of a group of order m ≤ g and l terms with at most 2^ν
values each, so n + l suffices for fixed g and ν. A false tag with the zero mask reports
infeasibility. A true tag with the same mask returns the empty set as an optimum. -/
theorem simultaneousStableSets (q g ν : ℕ) (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ (list solve : Program) (d e : ℕ), ∀ {n : ℕ} (H : SimpleGraph (Fin n)) (p : Fin n → ℤ),
      OddPackingAtMost H q →
      (StrongRun list d e n (graphInput H p) fun out ↦
        ∃ xs : List (Finset (Fin n)), out = .ofList .mask xs ∧ xs.length ≤ (n + 2)^d ∧
          (∀ X ∈ xs, H.IsIndepSet ↑X) ∧
          ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
            ∀ ψ : Finset (Fin n) → G, AritySum ν (fun i X ↦ i ∈ X) ψ →
              ListsMaxima xs (fun X ↦ H.IsIndepSet ↑X) (weight p) ψ) ∧
      ∀ {G : Type} [AddCommGroup G] {m l : ℕ} (a : Fin m ≃ G) (f : Fin l → Term n G) (r : G),
        m ≤ g → (∀ j, (f j).arity ≤ ν) →
        -- The graph and profits precede (addition table, (l indexed terms, target index)).
        -- Any numbering a of G works. It encodes the sums, each term's pattern values and r.
        StrongRun solve d e (n + l)
          (.pair (graphInput H p) (.pair (.fixedTable a)
            (.pair (.vec l fun i ↦ (f i).input a) (.groupIndex a r))))
          (StableReply H p (fun X ↦ ∑ j, (f j).eval X) r) := by
  sorry

/-! ## 15.4. Two-variable systems -/

/-- Theorem 15.4. A missing lower bound adds zero to total width Ξ. Crossed bounds make Q empty. -/
def Readings.Ξ (R : Readings n m) : ℕ :=
  ∑ i, (R.upper i - (R.lower i).getD (R.upper i)).toNat

/-- Theorem 15.4 (Two-variable systems). A true tag carries the finite lower bound.
A false tag marks an absent lower bound and carries an unused false bit. -/
def Readings.systemInput (R : Readings n m) : Value :=
  .pair (.integerMatrix R.A) (.pair (.integerVector R.upper)
    (.vec m fun i ↦ match R.lower i with
      | none => .pair (.bit false) (.bit false)
      | some z => .pair (.bit true) (.rat z)))

/-- Theorem 15.4 (Two-variable systems with group-valued labels). Assume Q is bounded and each
component has at most q vertex-disjoint unbalanced cycles. For every abelian group of order at
most g, a label is a linear group weight plus a sum of functions of at most ν two-sided readings
each. A single list of feasible integral points contains a profit maximizer for every attainable
value of every such label. The running time is polynomial in n, the number of readings and their
total two-sided width Ξ. Register lengths are polynomial in the binary input length for every Ξ. -/
theorem twoVariableSystems (q g ν : ℕ) (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ (program : Program) (d e : ℕ), ∀ {n m : ℕ} (R : Readings n m) (c : Fin n → ℤ),
      Bornology.IsBounded R.Q →
      -- Fin.elim0 supplies no table placements, leaving exactly the signed graph of readings.
      ComponentPacking (linkGraph R.A Fin.elim0) q →
      let input := start (.pair R.systemInput (.integerVector c))
      let feasible := fun x : Fin n → ℤ ↦ intVec ℝ x ∈ R.Q
      ∃ cost out, program.Exec input cost out ∧ cost.calls = 0 ∧
        cost.time ≤ (n + m + R.Ξ + 2)^d ∧
        cost.bits ≤ (n + m + input.width + 2)^e ∧
        ∃ xs, out = .ofList .integerVector xs ∧ (∀ x ∈ xs, feasible x) ∧
          ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
            ∀ ψ : (Fin n → ℤ) → G, R.labels ν ψ → ListsMaxima xs feasible (c ⬝ᵥ ·) ψ := by
  sorry

/-! ## 16.1. Potentials with tables -/

/-- Theorem 16.1. Terminals y₁,y₂,y₃ give (y₃−y₁,y₁−y₂,y₂−y₃). A missing terminal is zero. -/
def trace (y : Placement n) (x : Fin n → ℤ) : Triple :=
  let a := fun i ↦ match y i with
    | none => (0 : ℤ)
    | some (v, ε) => (ε : ℤ) * x v
  ![a 2 - a 0, a 0 - a 1, a 1 - a 2]

/-- Theorems 16.1 and 16.2. Each slot is empty for a missing terminal or unplaced coordinate.
A singleton stores the vertex index and a bit that is true exactly for the negative sign. -/
def placementInput (y : Placement n) : Value :=
  .vec 3 fun i ↦ .ofList (fun (v, ε) ↦
    .pair (.idx v.val) (.bit (decide (ε = -1)))) (y i).toList

/-- Theorems 16.1 and 16.2. Finite entries have integral costs, even though the exchange
property of Definition 12.1 allows rational costs for individual steps. -/
def IntegralCosts (C : TraceTable G) : Prop := ∀ i, ∃ a : ℤ, (C.entry i).c = a

/-- Theorem 16.1. The allowed traces are precisely the zero-sum integer points
of a coordinate box. The cheapest option satisfies (16.1). -/
def OptionTable (C : TraceTable ℕ) : Prop :=
  IntegralCosts C ∧ (∃ l u : Triple, ∀ ξ, ξ ∈ C.domain ↔ ξ ∈ W ∧ l ≤ ξ ∧ ξ ≤ u) ∧
    RootInequalities C.cheapest

/-- Theorem 16.1. Integral potentials have only integral upper bounds on unary and binary
readings. Each table has three ordered terminals, each zero or a signed potential. A repeated
vertex keeps the same sign within that table. For each allowed trace of cyclic differences,
the table lists options with integral costs. Add the cost of one option per table to a rational
linear cost on the potentials. In `TraceTable ℕ`, identifiers `h` distinguish options at a trace.
Scaling all costs by the product of the denominators preserves (16.1) and all minimizers. -/
structure Potentials (n m t : ℕ) where
  bounds : Readings n m
  upperOnly : ∀ i, bounds.lower i = none
  y : Fin t → Placement n
  consistent : ∀ j i i' v ε ε', y j i = some (v, ε) → y j i' = some (v, ε') → ε = ε'
  C : Fin t → TraceTable ℕ
  cost : IP.Fractions n

/-- Theorem 16.1. Integral potentials and one selection per table. -/
abbrev Potentials.Solution (P : Potentials n m t) :=
  (Fin n → ℤ) × ((j : Fin t) → Fin (P.C j).size)

/-- Theorem 16.1. A selection must realize the cyclic differences at its table. -/
def Potentials.Feasible (P : Potentials n m t) (z : P.Solution) : Prop :=
  intVec ℝ z.1 ∈ P.bounds.Q ∧ ∀ j, trace (P.y j) z.1 = ((P.C j).entry (z.2 j)).q

/-- Theorem 16.1. Under `OptionTable`, the real trace range is the convex hull of the
allowed integer traces. At each vertex of the sum-zero plane cut by an integral box,
two coordinates are at endpoints and the third is the negative of their sum. -/
def Potentials.Bounded (P : Potentials n m t) : Prop :=
  Bornology.IsBounded {x ∈ P.bounds.Q | ∀ j,
    let a := fun i ↦ match P.y j i with
      | none => (0 : ℝ)
      | some (v, ε) => ((ε : ℤ) : ℝ) * x v
    ![a 2 - a 0, a 0 - a 1, a 1 - a 2] ∈
      convexHull ℝ (intVec ℝ '' (↑(P.C j).domain : Set Triple))}

/-- Theorem 16.1. The objective adds the option costs to the linear cost. -/
def Potentials.price (P : Potentials n m t) (z : P.Solution) : ℚ :=
  IP.evaluate P.cost.val z.1 + ∑ j, ((P.C j).entry (z.2 j)).c

/-- Theorem 16.1. Each term sees at most ν selections, including trace and option. -/
def Potentials.labels [AddCommGroup G] (P : Potentials n m t) (ν : ℕ)
    (ψ : P.Solution → G) : Prop :=
  ∃ γ : Fin n → G, AritySum ν
    (fun j (z : P.Solution) ↦ (((P.C j).entry (z.2 j)).q, (z.2 j).val))
    (ψ - fun z : P.Solution ↦ IP.evaluate γ z.1)

/-- Theorem 16.1. Each absent lower bound uses two false bits. The rational linear cost
and the tables follow. Each table gives its placement and (trace, cost) pairs in entry order.
Selections and label queries use entry positions, so the input omits `h`. No query is supplied. -/
def Potentials.systemInput (P : Potentials n m t) : Value :=
  .pair P.bounds.systemInput (.pair (.fractions P.cost) (.vec t fun j ↦
    .pair (placementInput (P.y j)) (.vec (P.C j).size fun i ↦
      .pair (.integerVector ((P.C j).entry i).q) (.rat ((P.C j).entry i).c))))

/-- Theorems 16.1 and 16.2. A selection lists the index of the chosen entry in each table. -/
def choices {s : Fin t → ℕ} (i : ∀ j, Fin (s j)) : Value :=
  .vec t fun j ↦ .idx (i j).val

/-- Theorem 16.1. Encode a feasible potential and the selected options. -/
def Potentials.output (P : Potentials n m t) (z : P.Solution) : Value :=
  .pair (.integerVector z.1) (choices z.2)

/-- Theorem 16.1 (Potentials with tables on signed graphs). Assume the system including
trace ranges is bounded, each component has at most q vertex-disjoint unbalanced cycles,
and the tables have box domains and cheapest costs satisfying the root inequalities.
A deterministic strongly polynomial algorithm lists feasible integral potentials with
one option per table, counting explicit entries among the dimensions. For every abelian
group of order at most g and every label given by a linear weight on the potentials plus
terms on at most ν selections each, the list contains a minimizer of linear cost plus
option costs for every attainable label value. -/
theorem potentialsWithTablesStrong (q g ν : ℕ) (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ (program : Program) (d e : ℕ), ∀ {n m t : ℕ} (P : Potentials n m t),
      P.Bounded → ComponentPacking (linkGraph P.bounds.A P.y) q → (∀ j, OptionTable (P.C j)) →
      StrongRun program d e (n + m + t + ∑ j, (P.C j).size) P.systemInput fun out ↦
        ∃ xs, out = .ofList P.output xs ∧ (∀ z ∈ xs, P.Feasible z) ∧
          ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
            ∀ ψ : P.Solution → G, P.labels ν ψ →
              -- Maximizing the negative total cost gives a minimizer for each attainable label.
              ListsMaxima xs P.Feasible (fun z ↦ -P.price z) ψ := by
  sorry

/-! ## 16.2. Balances with tables -/

/-- Theorem 16.2. A placed table uses distinct vertices. An unplaced coordinate
must vanish on every entry. -/
def Placed (y : Placement n) (C : TraceTable G) : Prop :=
  (∀ i i' v ε ε', y i = some (v, ε) → y i' = some (v, ε') → i = i') ∧
    ∀ i, y i = none → ∀ j, (C.entry j).q i = 0

/-- Theorem 16.2. Add the signed trace coordinates at their vertices. -/
def balance (y : Fin t → Placement n) (ξ : Fin t → Triple) : Fin n → ℤ :=
  ∑ j, ∑ i, match y j i with
    | none => 0
    | some (v, ε) => ξ j i • signedUnit v ε

/-- Theorem 16.2. The input is (addition table, (tables, (balance, target index))).
Each table pairs its placement with entries (trace, (label index, cost)). The numbering e
of the m group elements is common to the addition table, the labels and the target. -/
def balanceInput [AddCommGroup G] (e : Fin m ≃ G) (y : Fin t → Placement n)
    (C : Fin t → TraceTable G) (b : Fin n → ℤ) (r : G) : Value :=
  .pair (.fixedTable e) (.pair (.vec t fun j ↦
    .pair (placementInput (y j)) (.vec (C j).size fun i ↦
      let z := (C j).entry i
      .pair (.integerVector z.q) (.pair (.groupIndex e z.h) (.rat z.c))))
    (.pair (.integerVector b) (.groupIndex e r)))

/-- Theorem 16.2. A true tag carries a least-cost selection with the prescribed balance
and label. A false tag reports infeasibility and carries an unused false bit. -/
def BalanceReply [AddCommGroup G] (y : Fin t → Placement n) (C : Fin t → TraceTable G)
    (b : Fin n → ℤ) (r : G) (out : Value) : Prop :=
  let feasible := fun i : ∀ j, Fin (C j).size ↦
    balance y (fun j ↦ ((C j).entry (i j)).q) = b ∧ (∑ j, ((C j).entry (i j)).h) = r
  let cost := fun i : ∀ j, Fin (C j).size ↦ ∑ j, ((C j).entry (i j)).c
  (out = .pair (.bit false) (.bit false) ∧ ¬ ∃ i, feasible i) ∨
    ∃ i, out = .pair (.bit true) (choices i) ∧ feasible i ∧ ∀ a, feasible a → cost i ≤ cost a

/-- Theorem 16.2 (Balances with tables on signed graphs). For integral costs and
the exchange property, find a cheapest selection of prescribed balance and label
or report infeasibility in strongly polynomial time. The packing bound is per component. -/
theorem balancesWithTables (q g : ℕ) (hg : 2 ≤ g) :
    ∃ (program : Program) (d e : ℕ), ∀ {n t m : ℕ} {G : Type} [AddCommGroup G]
      (a : Fin m ≃ G) (y : Fin t → Placement n) (C : Fin t → TraceTable G) (b : Fin n → ℤ)
      (r : G), m ≤ g → (∀ j, IntegralCosts (C j) ∧ (C j).Exchange ∧ Placed (y j) (C j)) →
      -- The matrix has no rows, so no reading adds an edge. Only the table links remain.
      ComponentPacking (linkGraph (0 : Matrix (Fin 0) (Fin n) ℤ) y) q →
      StrongRun program d e (n + t + ∑ j, (C j).size) (balanceInput a y C b r)
        (BalanceReply y C b r) := by
  sorry

/-! ## 17.1–17.2. Coupled lattices and fractional packings -/

/-- Section 17. A word is a nonzero binary vector of the kernel. -/
def Word (T : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) : Prop :=
  Binary x ∧ T *ᵥ x = 0 ∧ x ≠ 0

/-- Section 17. For T totally unimodular represent a positive circuit by its
indicator. Minimality compares its support with all nonnegative real kernel vectors. -/
def PositiveCircuit (T : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) : Prop :=
  Word T x ∧ ∀ y : Fin n → ℝ, (∀ i, 0 ≤ y i) → y ≠ 0 →
    realMat T *ᵥ y = 0 → (∀ i, x i = 0 → y i = 0) → ∀ i, y i = 0 → x i = 0

/-- Section 17. In a conformal sum the parts agree weakly in sign at every coordinate.
A conformal partition in Y has nonzero parts in Y, counted with multiplicity. -/
def Partition (Y : Submodule ℤ (Fin n → ℤ)) (x : Fin n → ℤ)
    (y : Fin m → Fin n → ℤ) : Prop :=
  (∑ i, y i) = x ∧ (∀ i, y i ∈ Y ∧ y i ≠ 0) ∧ ∀ i j e, 0 ≤ y i e * y j e

/-- Section 17. Width of a nonempty rational polytope. For k > 0 the ranges of nonzero integral
forms attain a minimum since a common vertex denominator scales them to nonnegative integers.
For k = 0 there are no nonzero directions and the empty infimum in ℝ is zero. -/
def finiteWidth (K : Set (Fin k → ℝ)) : ℝ :=
  ⨅ a : {a : Fin k → ℤ // a ≠ 0},
    sSup ((fun x ↦ intVec ℝ a.val ⬝ᵥ x) '' K) - sInf ((fun x ↦ intVec ℝ a.val ⬝ᵥ x) '' K)

/-- Section 17. The empty set has width −∞, so it fails every finite lower bound.
The level polytopes in Lemma 17.5 and Theorems 17.10–17.11 contain zero and use
`finiteWidth` directly. -/
def WidthAtLeast (K : Set (Fin k → ℝ)) (r : ℝ) : Prop :=
  K.Nonempty ∧ r ≤ finiteWidth K

/-- Lemma 17.1 (TU systems on subtrees). For every rooting of a signed sum tree
as in Theorem 6.4, the coupled lattice of each rooted subtree, including the
whole tree and each side with its boundary trace, is exactly an integer TU kernel. -/
theorem tuSystemsOnSubtrees {n m : ℕ} {b l : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (hT : TU T)
    (S : SignedSumTree n b l) (hS : S.Valid T) (B : Set (Fin b)) (hB : S.RootedSubtree B) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (S.Coordinates B) ℤ), TU A ∧
      ∀ x, A *ᵥ x = 0 ↔ S.Coupled B x := by
  sorry

/-- Theorem 17.2. Every finite family of indicators satisfying P with pairwise disjoint supports
has at most q members. Disjointness means that each coordinate has load at most one. -/
def DisjointBound (P : (Fin n → ℤ) → Prop) (q : ℕ) : Prop :=
  ∀ (r : ℕ) (x : Fin r → Fin n → ℤ), (∀ j, P (x j)) →
    (∀ i, ∑ j, x j i ≤ 1) → r ≤ q

/-- Theorems 17.2–17.3. For any finite family of indicators satisfying P, nonnegative real weights
with load at most one per coordinate sum to at most c. Repeated indicators add their weights. -/
def PackingBound (P : (Fin n → ℤ) → Prop) (c : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → Fin n → ℤ) (w : I → ℝ),
    (∀ j, P (x j)) → (∀ j, 0 ≤ w j) → (∀ i, ∑ j, w j * (x j i : ℝ) ≤ 1) → ∑ j, w j ≤ c

/-- Theorem 17.2 (Fractional packing of positive circuits). Bounding the number
of disjoint positive circuits of a TU matrix bounds every fractional packing. -/
theorem fractionalPackingOfPositiveCircuits (q : ℕ) :
    ∃ c : ℕ, ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ), TU T →
      DisjointBound (PositiveCircuit T) q → PackingBound (PositiveCircuit T) c := by
  sorry

/-- Section 17.2. Σ(T) consists of zero and all labels of words. -/
def wordLabels [AddCommGroup G] (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) : Set G :=
  insert 0 (IP.evaluate γ '' {x | Word T x})

/-- Theorem 17.3 (Fractional packing of words with labels outside a subgroup).
If G₁ contains every subgroup in Σ(T), the fractional packing weight of words
with labels outside G₁ is bounded in terms of G. For p ≥ 2 coprime to |G|, suppose
every zero-label word has value divisible by p. Then the fractional packing weight
of words of nonzero value modulo p is bounded in terms of G and p.
These words include the positive circuits of such value. -/
theorem fractionalPackingOfWords (G : Type) [AddCommGroup G] [Fintype G] :
    (∃ c : ℝ, ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G)
      (G₁ : AddSubgroup G), TU T →
      (∀ H : AddSubgroup G, (H : Set G) ⊆ wordLabels T γ → H ≤ G₁) →
      PackingBound (fun x ↦ Word T x ∧ IP.evaluate γ x ∉ G₁) c) ∧
    ∀ p : ℕ, 2 ≤ p → Nat.Coprime p (Fintype.card G) → ∃ c : ℝ,
      ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) (a : Fin n → ℤ), TU T →
        (∀ x, Word T x → IP.evaluate γ x = 0 → (p : ℤ) ∣ a ⬝ᵥ x) →
        PackingBound (fun x ↦ Word T x ∧ ¬ (p : ℤ) ∣ a ⬝ᵥ x) c := by
  sorry

/-! ## 17.3. Width, interpolation and splitting -/

/-- Section 17.3. Integer kernel, allowing a stack of matrices as the argument. -/
def kerZ {I : Type} (T : Matrix I (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) :=
  LinearMap.ker T.mulVecLin

/-- Section 17.3. A primitive integral level direction is nonzero with gcd one. -/
def Primitive (ζ : Fin k → ℤ) : Prop :=
  ζ ≠ 0 ∧ Finset.univ.gcd (fun i ↦ (ζ i).natAbs) = 1

/-- Section 17.3. Every positive multiple of a primitive level splits conformally
into parts with multipliers between 1 and B. Subgroups of ℤⁿ are ℤ-submodules. -/
def SplittingBound (Y : Submodule ℤ (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ)
    (B : ℕ) : Prop :=
  1 ≤ B ∧ ∀ z ∈ Y, ∀ ζ, Primitive ζ → ∀ a : ℕ, 1 ≤ a → F *ᵥ z = a • ζ →
    ∃ (r : ℕ) (y : Fin r → Fin n → ℤ), Partition Y z y ∧
      ∀ i, ∃ j ∈ Finset.Icc 1 B, F *ᵥ y i = j • ζ

/-- Lemma 17.4 (Integer points in wide rational polytopes). A rational polytope
of width at least (4ᵏ − 1)/3 contains an integer point. Even for k = 0, when the
threshold is zero, `WidthAtLeast` excludes the empty hull. -/
theorem integerPointsInWidePolytopes {k : ℕ} (P : Finset (Fin k → ℚ))
    (hw : WidthAtLeast (convexHull ℝ (ratVec ℝ '' (P : Set (Fin k → ℚ)))) (((4 : ℝ)^k - 1) / 3)) :
    ∃ z : Fin k → ℤ, intVec ℝ z ∈ convexHull ℝ (ratVec ℝ '' (P : Set (Fin k → ℚ))) := by
  sorry

/-- Lemma 17.5 and Section 17.4. The level polytope 𝒦 of the real kernel in the unit box. -/
def levelPolytope (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ) :
    Set (Fin k → ℝ) :=
  (realMat F).mulVec '' {x | realMat T *ᵥ x = 0 ∧ 0 ≤ x ∧ x ≤ 1}

/-- Lemma 17.5. For general T the primitive circuit need not be binary.
Load is charged once per coordinate of its support, irrespective of magnitude. -/
def MarkedPacking (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
    (p : ℕ) (a : Fin k → ℤ) (mass : ℝ) : Prop :=
  ∃ (r : ℕ) (κ : Fin r → Fin n → ℤ) (w : Fin r → ℝ),
    (∀ i, Circuit (kernel T) (κ i) ∧ 0 ≤ κ i ∧ ¬ (p : ℤ) ∣ a ⬝ᵥ (F *ᵥ κ i)) ∧
    (∀ i, 0 ≤ w i) ∧ (∀ e, ∑ i, (if κ i e = 0 then 0 else w i) ≤ 1) ∧ mass ≤ ∑ i, w i

/-- Lemma 17.5 (Large width forces a marked packing). Let T and F be integral, with k ≥ 1 rows
in F and full row rank in the stack [T; F]. Let D be its largest absolute maximal minor and
D_T the corresponding maximum for T divided by the gcd of its maximal minors. Let w be the
width of the level polytope {Fx | x ∈ [0,1]ⁿ, Tx = 0}. For a prime p > max(D, D_T) and an
integral row a nonzero modulo p, the primitive nonnegative circuits κ of ker T with aFκ ≠ 0
modulo p admit a fractional packing of total weight at least 3w/(2(4ᵏ − 1)D). -/
theorem largeWidthForcesMarkedPacking {n m k : ℕ} (T : Matrix (Fin m) (Fin n) ℤ)
    (F : Matrix (Fin k) (Fin n) ℤ) (hk : 1 ≤ k)
    (hfull : LinearIndependent ℚ (overQ (T.fromRows F)).row)
    (p : ℕ) (hp : p.Prime) (a : Fin k → ℤ) (ha : ∃ i, ¬ (p : ℤ) ∣ a i) :
    let D := rankMinorMax (T.fromRows F)
    let D_T := rankMinorMax T / content T
    let w := finiteWidth (levelPolytope T F)
    max D D_T < p → MarkedPacking T F p a (3 * w / (2 * (4^k - 1) * D)) := by
  sorry

/-- Lemmas 17.6 and 17.7. The scaled bound B̂ = B_G · B_G! with B_G = |G|B. -/
def scaledBound (G : Type) [Fintype G] (B : ℕ) : ℕ :=
  let B₀ := Fintype.card G * B
  B₀ * B₀.factorial

/-- Lemmas 17.6 and 17.7. An integral residue class t + Sℤᵏ. -/
def residue (t : Fin k → ℤ) (S : ℕ) : Set (Fin k → ℤ) :=
  {z | ∃ w : Fin k → ℤ, z = t + S • w}

/-- Lemmas 17.6 and 17.7. The labelled integer points before imposing any
congruence on their levels. -/
def labelledBox [AddCommGroup G] (T : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (γ : (Fin n → ℤ) →+ G) (r : G) (l u : Fin n → ℤ) : Set (Fin n → ℤ) :=
  {x | l ≤ x ∧ x ≤ u ∧ T *ᵥ x = b ∧ γ x = r}

/-- Lemma 17.6 and Proposition 18.5. A real convex combination of points in X of mean level t. -/
def Mixture {l : ℕ} (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ)
    (x : Fin l → Fin n → ℤ) (a : Fin l → ℝ) : Prop :=
  (∀ i, x i ∈ X ∧ 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
    (∑ i, a i • intVec ℝ (F *ᵥ x i)) = intVec ℝ t

/-- Lemma 17.6 (Interpolation from bounded splitting). For the specified modulus
M B̂, every mixture with mean level t admits a labelled point of level exactly t
whose price is at most the mean. No total unimodularity is assumed. -/
theorem interpolationFromSplitting {n m k : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
    (B : ℕ) (hB : SplittingBound (kerZ T) F B) (γ : (Fin n → ℤ) →+ G)
    (M : ℕ) (hM : 2 * (k + 1) ≤ M) (l u : Fin n → ℤ) (b : Fin m → ℤ)
    (t : Fin k → ℤ) (r : G) :
    let S := M * scaledBound G B
    let X := {x ∈ labelledBox T b γ r l u | F *ᵥ x ∈ residue t S}
    ∀ (c : Fin n → ℤ) {j : ℕ} (x : Fin j → Fin n → ℤ) (a : Fin j → ℝ),
      Mixture X F t x a → ∃ y ∈ X, F *ᵥ y = t ∧
        ((c ⬝ᵥ y : ℤ) : ℝ) ≤ ∑ i, a i * (c ⬝ᵥ x i : ℤ) := by
  sorry

/-- Lemma 17.7. Take the real convex hull of integer levels. -/
def levelHull (A : Set (Fin k → ℤ)) : Set (Fin k → ℝ) := convexHull ℝ (intVec ℝ '' A)

/-- Lemma 17.7 (Interpolation in a wide residue class). If the residue hull P is wide,
the full level hull 𝒦 lies in P + η(P − P), where η = (S + 1)/(lS). Every level z
congruent to t modulo S with z + η(P − P) ⊆ 𝒦 is attained. For k = 0 the bound is
zero, so `WidthAtLeast` requires precisely that the residue hull be nonempty. -/
theorem interpolationInWideResidueClass {n m k : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
    (B : ℕ) (hB : SplittingBound (kerZ T) F B) (γ : (Fin n → ℤ) →+ G)
    (lower upper : Fin n → ℤ) (b : Fin m → ℤ) (t : Fin k → ℤ) (r : G)
    (l : ℕ) (hl : 1 ≤ l) :
    let S := 2 * (k + 1) * scaledBound G B
    let S' := l * S + S + 1
    let η := ((S : ℝ) + 1) / (l * (S : ℝ))
    let FX := F.mulVec '' labelledBox T b γ r lower upper
    let 𝒦 := levelHull FX
    let P := levelHull (FX ∩ residue t S)
    WidthAtLeast P ((S : ℝ) * S' * (4^k - 1) / 3) →
      𝒦 ⊆ P + η • (P - P) ∧
      ∀ z ∈ residue t S, {intVec ℝ z} + η • (P - P) ⊆ 𝒦 → z ∈ FX := by
  sorry

/-- Lemma 17.8. A longest partition maximizes the number of parts among all
conformal partitions of the same vector in Y. -/
def Longest (Y : Submodule ℤ (Fin n → ℤ)) (x : Fin n → ℤ)
    (y : Fin m → Fin n → ℤ) : Prop :=
  Partition Y x y ∧ ∀ {r : ℕ} (z : Fin r → Fin n → ℤ), Partition Y x z → r ≤ m

/-- Section 17.3. A Graver element is nonzero and has no two-part conformal partition. -/
def Graver (Y : Submodule ℤ (Fin n → ℤ)) (x : Fin n → ℤ) : Prop :=
  x ∈ Y ∧ x ≠ 0 ∧ ¬ ∃ y : Fin 2 → Fin n → ℤ, Partition Y x y

/-- Lemma 17.8. The box has the negative sum of the negative-sign parts and
the sum of the positive-sign parts as opposite corners, in either order per coordinate. -/
def PartBox (y : Fin m → Fin n → ℤ) (ε : Fin m → ℤˣ) : Set (Fin n → ℤ) :=
  let a := -(∑ i, if ε i = -1 then y i else 0)
  let b := ∑ i, if ε i = 1 then y i else 0
  {z | ∀ e, min (a e) (b e) ≤ z e ∧ z e ≤ max (a e) (b e)}

/-- Lemma 17.8. Test any selection of parts of a longest partition with independent
levels. The rational combination has a level in sℤᵏ, represented by s times v. -/
def PartitionTest (Y : Submodule ℤ (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ)
    (ρ : ℝ) (s : ℕ) : Prop :=
  ∀ x ∈ Y, ∀ {m : ℕ} (y : Fin m → Fin n → ℤ), Longest Y x y →
    ∀ {r : ℕ} (ι : Fin r ↪ Fin m) (ε : Fin r → ℤˣ) (α : Fin r → ℚ),
      LinearIndependent ℚ (fun i ↦ intVec ℚ (F *ᵥ y (ι i))) →
      (∀ i, 0 ≤ α i) → (∑ i, (α i : ℝ)) ≤ ρ → ∀ v : Fin k → ℤ,
      (∑ i, (α i * ((ε i : ℤ) : ℚ)) • intVec ℚ (F *ᵥ y (ι i))) = intVec ℚ (s • v) →
      ∃ z ∈ Y, F *ᵥ z = s • v ∧ z ∈ PartBox (y ∘ ι) ε

/-- Lemma 17.8 (Splitting from rounding on longest partitions). The partition test gives
a splitting bound B depending only on k, s and ρ. Every conformal partition in Y of
a Graver element of Y ∩ ker F has at most (2B · B!)^k parts. -/
theorem splittingFromLongestPartitions (k s : ℕ) (ρ : ℝ) (hk : 1 ≤ k)
    (hs : 1 ≤ s) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ B : ℕ, ∀ {n : ℕ} (Y : Submodule ℤ (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ),
      PartitionTest Y F ρ s → SplittingBound Y F B ∧
      ∀ x, Graver (Y ⊓ kerZ F) x → ∀ {m : ℕ} (y : Fin m → Fin n → ℤ),
        Partition Y x y → m ≤ (2 * B * B.factorial)^k := by
  sorry

/-- Lemma 17.9. Each copy is a signed unit column, and every original row occurs. -/
def CopyMatrix (C : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  (∀ j, ∃ i ε, C.col j = signedUnit i ε) ∧ ∀ i, ∃ j, C i j ≠ 0

/-- Lemmas 17.9, 18.3 and 18.4. No c + 1 nonzero binary vectors of the space
have pairwise disjoint supports. -/
def FewWords (R : RationalSpace E) (c : ℕ) : Prop :=
  ¬ ∃ y : Fin (c + 1) → E → ℤ,
    (∀ i, Binary (y i) ∧ y i ≠ 0 ∧ y i ∈ lattice R) ∧
    Pairwise fun i j ↦ Disjoint (Function.support (y i)) (Function.support (y j))

/-- Lemmas 17.9 and 18.4. The diagonal sign matrix acts on all copies. -/
def signs (ε : Fin m → ℤˣ) : Matrix (Fin m) (Fin m) ℤ := diagonal fun i ↦ (ε i : ℤ)

/-- Lemma 17.9. Test the unsigned section for ones and few disjoint words.
After signing, round any small nonnegative vector of divisible level on J to a
binary vector on J of the same level. The rounded vector may be zero. -/
def CopyTest (Θ : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
    (ρ : ℝ) (s : ℕ) : Prop :=
  ∀ {r : ℕ} (C : Matrix (Fin n) (Fin r) ℤ), CopyMatrix C → ∀ J : Set (Fin r),
    let R := sect (kernel (Θ * C)) J
    1 ∈ R → FewWords R k → ∀ ε : Fin r → ℤˣ,
      let T' := Θ * C * signs ε
      let F' := F * C * signs ε
      ∀ x : Fin r → ℝ, 0 ≤ x → realMat T' *ᵥ x = 0 → Function.support x ⊆ J →
        ‖x‖ ≤ ρ → ∀ v : Fin k → ℤ, realMat F' *ᵥ x = intVec ℝ (s • v) →
          ∃ z, Binary z ∧ T' *ᵥ z = 0 ∧ Function.support z ⊆ J ∧ F' *ᵥ z = s • v

/-- Lemma 17.9 (Splitting from rounding on signed copies). The copy test
implies the longest partition test and hence splitting uniformly in k, s and ρ.
Θ denotes the matrix written Θᵀ in the paper. -/
theorem splittingFromSignedCopies (k s : ℕ) (ρ : ℝ) (hk : 1 ≤ k)
    (hs : 1 ≤ s) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ B : ℕ, ∀ {n m : ℕ} (Θ : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ),
      CopyTest Θ F ρ s → PartitionTest (kerZ Θ) F ρ s ∧ SplittingBound (kerZ Θ) F B := by
  sorry

/-! ## 17.4–17.5. Uniform bounds for TU matrices with extra rows -/

/-- Sections 17.4–17.5. Independence of the stacked rows means T has full row rank
and the added rows are independent on its kernel. D bounds the unnormalized minors. -/
def Admissible (D : ℕ) (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  TU T ∧ LinearIndependent ℚ (overQ (T.fromRows F)).row ∧ DeltaModular (T.fromRows F) D

/-- Section 17.4. The set 𝒜 of word levels and zero. -/
def wordLevels (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ) :
    Set (Fin k → ℤ) :=
  insert 0 (F.mulVec '' {x | Word T x})

/-- Theorem 17.10. The kernel meets the box with margin ϑ. -/
def Margin (T : Matrix (Fin m) (Fin n) ℤ) (ϑ : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, realMat T *ᵥ x = 0 ∧ ∀ i, ϑ ≤ x i ∧ x i ≤ 1 - ϑ

/-- Theorem 17.10(1). The d real affine hyperplanes have nonzero normals. -/
def Covered (A : Set (Fin k → ℤ)) (d : ℕ) : Prop :=
  ∃ (a : Fin d → Fin k → ℝ) (b : Fin d → ℝ),
    (∀ i, a i ≠ 0) ∧ ∀ x ∈ A, ∃ i, a i ⬝ᵥ intVec ℝ x = b i

/-- Theorem 17.10(1). At fixed margin and cover size one bound works in all
ranks from 1 through k and for all dimensions of T. -/
def CoverBound (k D : ℕ) : Prop :=
  ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1/2 → ∀ d : ℕ, 1 ≤ d → ∃ w : ℝ,
    ∀ {r n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin r) (Fin n) ℤ),
      1 ≤ r → r ≤ k → Admissible D T F → Margin T ϑ → Covered (wordLevels T F) d →
        finiteWidth (levelPolytope T F) ≤ w

/-- Theorem 17.10(2). For nonzero real polynomials vanishing on the word levels
and zero, the uniform width bound is linear in the total degree. -/
def PolynomialBound (k D : ℕ) : Prop :=
  ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1/2 → ∃ w : ℝ, ∀ {r n m : ℕ}
    (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin r) (Fin n) ℤ),
    1 ≤ r → r ≤ k → Admissible D T F → Margin T ϑ → ∀ p : MvPolynomial (Fin r) ℝ,
      p ≠ 0 → 1 ≤ p.totalDegree → (∀ x ∈ wordLevels T F, MvPolynomial.eval (intVec ℝ x) p = 0) →
        finiteWidth (levelPolytope T F) ≤ w * p.totalDegree

/-- Theorems 17.10(3) and 17.11(ii). Round a small real kernel point with
level divisible by s, preserving that level. -/
def Rounding (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
    (ρ : ℝ) (s : ℕ) : Prop :=
  ∀ x : Fin n → ℝ, realMat T *ᵥ x = 0 → (∀ i, 0 ≤ x i ∧ x i ≤ ρ) →
    ∀ v : Fin k → ℤ, realMat F *ᵥ x = intVec ℝ (s • v) → s • v ∈ wordLevels T F

/-- Theorem 17.10(3). Both constants are uniform across the indicated ranks. -/
def UniformRounding (k D : ℕ) : Prop :=
  ∃ (ρ : ℝ) (s : ℕ), 0 < ρ ∧ 1 ≤ s ∧ ∀ {r n m : ℕ}
    (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin r) (Fin n) ℤ),
    1 ≤ r → r ≤ k → Admissible D T F → Rounding T F ρ s

/-- Theorem 17.10 (Covers, polynomials and rounding). For admissible pairs with r rows in F,
1 ≤ r ≤ k, let 𝒜 consist of zero and the word levels, and let 𝒦 be their convex hull.
The following uniform assertions are equivalent. The first two assume that ker T meets
[ϑ, 1 − ϑ]ⁿ for a fixed 0 < ϑ ≤ 1/2.

1. If d ≥ 1 proper affine hyperplanes cover 𝒜, the width of 𝒦 is bounded for fixed ϑ and d.
2. If a nonzero real polynomial of degree d ≥ 1 vanishes on 𝒜, the width of 𝒦 is at most
   w(ϑ) · d, where w(ϑ) is independent of d.
3. For some ρ > 0 and integer s ≥ 1, every x ∈ ker T with 0 ≤ x ≤ ρ𝟙 and Fx ∈ sℤʳ has Fx ∈ 𝒜.

Each assertion gives a common splitting bound for k + 1 rows in F with the same minor bound D. -/
theorem coversPolynomialsAndRounding (k D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    (CoverBound k D ↔ PolynomialBound k D) ∧ (PolynomialBound k D ↔ UniformRounding k D) ∧
    (UniformRounding k D → ∃ B : ℕ, ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ)
      (F : Matrix (Fin (k + 1)) (Fin n) ℤ), Admissible D T F → SplittingBound (kerZ T) F B) := by
  sorry

/-- Theorem 17.11(iii). For each Q the two widths diverge together in the stated
direction. The numbers of rows and columns of T may vary along the sequence. -/
def WidthTransfer (k D : ℕ) : Prop :=
  ∀ Q : ℕ, 1 ≤ Q → ∀ (m n : ℕ → ℕ) (T : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ)
    (F : ∀ i, Matrix (Fin k) (Fin (n i)) ℤ), (∀ i, Admissible D (T i) (F i)) →
    Filter.Tendsto (fun i ↦ finiteWidth (levelPolytope (T i) (F i))) Filter.atTop Filter.atTop →
    Filter.Tendsto (fun i ↦
      finiteWidth (levelHull (wordLevels (T i) (F i) ∩ residue 0 Q))) Filter.atTop Filter.atTop

/-- Theorem 17.11 (Splitting and rounding). Let T be totally unimodular of full row rank.
The k integral rows of F are independent on ker T, and the maximal minors of the stacked
matrix have absolute value at most D. Uniform splitting gives a proper subword at an
intermediate positive level when the primitive multiplier exceeds B. Small nonnegative
kernel points with level divisible by s round exactly. For each fixed Q ≥ 1, if the width
of the level polytope tends to infinity along a sequence of such pairs, so does the width
of the convex hull of the levels in 𝒜 divisible by Q. -/
theorem splittingAndRounding (k D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    ∃ (B s : ℕ) (ρ : ℝ), 1 ≤ B ∧ 1 ≤ s ∧ 0 < ρ ∧
      (∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ),
        Admissible D T F → SplittingBound (kerZ T) F B ∧
        (∀ z, Word T z → ∀ ζ, Primitive ζ → ∀ a : ℕ, B < a → F *ᵥ z = a • ζ →
          ∃ x, Word T x ∧ x ≤ z ∧ ∃ j : ℕ, 0 < j ∧ j < a ∧ F *ᵥ x = j • ζ) ∧
        Rounding T F ρ s) ∧ WidthTransfer k D := by
  sorry

/-- Corollary 17.12 (Graver length). Every conformal decomposition in kerℤ T
of a Graver element of the stacked integer kernel has uniformly bounded length. -/
theorem graverLength (k D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    ∃ B' : ℕ, ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ),
      Admissible D T F → ∀ z, Graver (kerZ (T.fromRows F)) z →
        ∀ {r : ℕ} (y : Fin r → Fin n → ℤ), Partition (kerZ T) z y → r ≤ B' := by
  sorry

/-! ## 18.1. Whole spaces of systems -/

/-- Lemma 18.1 (Minor bound of a system). The maximal-minor ratios of the row
space and kernel agree and are at most 2^q. The rows may be dependent. -/
theorem minorBoundOfSystem {n : ℕ} (q : ℕ) (S : TUBlocks n) (hS : S.System)
    (hH : S.linkGraph.PackingAtMost q) :
    μ (row (S.M.fromRows S.P)) = μ (kernel (S.M.fromRows S.P)) ∧
      μ (kernel (S.M.fromRows S.P)) ≤ 2^q := by
  sorry

/-- Theorem 18.2. A bit selects the kernel or row space. For graph traversal,
`terminalMask` collects the presence bits already paired with signs in `S.input`.
`boundMask` tells the machine which endpoints carry a numerical payload. -/
def wholeSpaceInput (S : TUBlocks n) (useKernel : Bool) (B : Box n) : Value :=
  .pair (.pair S.terminalMask S.input) (.pair (.bit useKernel) (.pair B.boundMask B.input))

/-- Theorem 18.2 (Box optimization on the whole space of a system). For bounded
group order and bounded packing per link component, solve the labelled box problem
on a rational translate in deterministic strongly polynomial time. The bit useKernel
selects the kernel when true and the row space when false. Terminal lists may have
arbitrary size and the rows may be dependent. Report infeasibility, return an optimal
point, or certify unboundedness by a feasible point and an integral improving direction
of label zero that preserves feasibility at every nonnegative integral step. -/
theorem boxOptimizationOnWholeSpace (g q : ℕ) (hg : 1 ≤ g) :
    ∃ (program : Program) (d e : ℕ), ∀ {n : ℕ} (S : TUBlocks n) (useKernel : Bool) (B : Box n),
      S.System → ComponentPacking S.linkGraph q → B.labels.m ≤ g →
      StrongRun program d e (n + S.m + S.v + S.t) (wholeSpaceInput S useKernel B)
        (Returns (B.Correct (S.space useKernel))) := by
  sorry

/-! ## 18.2. Zero pins and TU sections -/

/-- Section 18.2. A TU kernel has a totally unimodular system of defining rows. -/
def TUKernel [Fintype E] (R : RationalSpace E) : Prop :=
  ∃ (r : ℕ) (T : Matrix (Fin r) E ℤ), TU T ∧ R = kernel T

/-- Lemmas 18.3 and 18.4. Multiply coordinates by their respective signs. -/
def signedSpace [Fintype E] (R : RationalSpace E) (ε : E → ℤˣ) : RationalSpace E :=
  R.map (overQ (diagonal fun i ↦ (ε i : ℤ))).mulVecLin

/-- Lemma 18.3. Pin P to zero and discard it. Every further section, including
the whole remaining set, stays a TU kernel under arbitrary sign changes. -/
def LeavesTUKernel (R : RationalSpace (Fin n)) (pins : ℕ) : Prop :=
  ∃ P : Set (Fin n), P.ncard ≤ pins ∧ TUKernel (sect R Pᶜ) ∧
    ∀ J ⊆ Pᶜ, ∀ ε : J → ℤˣ, TUKernel (signedSpace (sect R J) ε)

/-- Lemma 18.3 (Few zero pins leave a TU kernel). With ones and few disjoint
words, either a minor bound or a global packing bound gives a uniform pin bound.
The resulting TU kernel persists under further zero pins and column sign changes. -/
theorem fewZeroPins (c : ℕ) (hc : 1 ≤ c) :
    (∀ D : ℕ, 1 ≤ D → ∃ pins : ℕ, ∀ {n : ℕ} (S : TUBlocks n), S.System →
      let R := kernel (S.M.fromRows S.P)
      1 ∈ R → FewWords R c → μ R ≤ D → LeavesTUKernel R pins) ∧
    (∀ q : ℕ, ∃ pins : ℕ, ∀ {n : ℕ} (S : TUBlocks n), S.System →
      let R := kernel (S.M.fromRows S.P)
      1 ∈ R → FewWords R c → S.linkGraph.PackingAtMost q → LeavesTUKernel R pins) := by
  sorry

/-- Lemma 18.4 (A TU section for row spaces). Take an independent system whose link graph
has at most q vertex-disjoint unbalanced cycles. Pull its row space back along the copy
matrix C. The unsigned section R'[J] contains ones and has at most c disjoint nonzero
binary words. After signing, U = ker T_U. The stack of T_U with the k₀ rows of F_U has
independent rows and maximal minors of absolute value at most D.
For some cᵣ depending only on c, D, q and k₀, any nonnegative x in U supported on J with
integral level F_U x and ‖x‖ ≤ 1 / cᵣ can be moved to a TU kernel U[J'] inside its support,
preserving nonnegativity and level with ‖x'‖ ≤ cᵣ * ‖x‖. -/
theorem tuSectionForRowSpaces (c D q k₀ : ℕ) (hc : 1 ≤ c) (hD : 1 ≤ D) :
    ∃ cᵣ : ℝ, 0 < cᵣ ∧ ∀ {n r m : ℕ} (S : TUBlocks n) (C : Matrix (Fin n) (Fin r) ℤ)
      (J : Set (Fin r)) (ε : Fin r → ℤˣ) (T_U : Matrix (Fin m) (Fin r) ℤ)
      (F_U : Matrix (Fin k₀) (Fin r) ℤ),
      S.System → S.Independent → S.linkGraph.PackingAtMost q → CopyMatrix C →
      let R' := (row (S.M.fromRows S.P)).comap (overQ C).mulVecLin
      let U := signedSpace R' ε
      1 ∈ sect R' J → FewWords (sect R' J) c → U = kernel T_U →
      LinearIndependent ℚ (overQ (T_U.fromRows F_U)).row → DeltaModular (T_U.fromRows F_U) D →
      ∀ x ∈ U, 0 ≤ x → Function.support x ⊆ J →
        (∃ b : Fin k₀ → ℤ, overQ F_U *ᵥ x = intVec ℚ b) → ‖x‖ ≤ 1 / cᵣ →
        ∃ J' ⊆ Function.support x, ∃ x' ∈ U, 0 ≤ x' ∧ Function.support x' ⊆ J' ∧
          overQ F_U *ᵥ x' = overQ F_U *ᵥ x ∧ ‖x'‖ ≤ cᵣ * ‖x‖ ∧ TUKernel (sect U J') := by
  sorry

/-! ## 18.3. The least modulus for affine pricing -/

/-- Section 18.3. The relaxation Xⱼ keeps exactly the points whose level is
congruent to t modulo j. -/
def atModulus (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ)
    (j : ℕ) : Set (Fin n → ℤ) :=
  {x ∈ X | F *ᵥ x ∈ residue t j}

/-- Section 18.3. The exact slice X₌ imposes equality in every row of F. -/
def exactSlice (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ) :
    Set (Fin n → ℤ) :=
  {x ∈ X | F *ᵥ x = t}

/-- Equation (18.1). Compute the minimum profit at box endpoints. For x ∈ [ℓ,u], the
low digits of a(x) − 1 give the shifted coordinates. Index i starts at zero. -/
def refinedProfit (p ℓ u x : Fin n → ℤ) : ℤ :=
  let Q := 2 + ∑ i, (u i - ℓ i)
  let pMin := ∑ i, min (p i * ℓ i) (p i * u i)
  1 + Q^n * (p ⬝ᵥ x - pMin) + ∑ i, Q^i.val * (x i - ℓ i)

/-- Equation (18.1) (Refined profit). The sum of the coordinatewise endpoint minima
equals the given box minimum pMin, yielding the radix identity for every integral x.
Consequently, for x ∈ [ℓ,u] the low n digits of a(x) − 1 in base Q recover x − ℓ. -/
theorem refinedProfitRadix {n : ℕ} (p ℓ u x : Fin n → ℤ) (h : ℓ ≤ u) (pMin : ℤ)
    (hmin : IsLeast ((fun y ↦ p ⬝ᵥ y) '' Set.Icc ℓ u) pMin) :
    let Q := 2 + ∑ i, (u i - ℓ i)
    refinedProfit p ℓ u x = 1 + Q^n * (p ⬝ᵥ x - pMin) + ∑ i, Q^i.val * (x i - ℓ i) := by
  sorry

/-- Equation (18.2). At target t (τ), an exact price certificate has nonnegative
intercept z (λ₀), bounds a on Xⱼ, and has z = 0 or is tight at an exact point. -/
def ExactPriceCertificate (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ)
    (t : Fin k → ℤ) (a : (Fin n → ℤ) → ℤ) (j : ℕ) (z : ℚ) («λ» : Fin k → ℚ) : Prop :=
  0 ≤ z ∧ (∀ x ∈ atModulus X F t j, (a x : ℚ) ≤ z + «λ» ⬝ᵥ intVec ℚ (F *ᵥ x - t)) ∧
    (z = 0 ∨ ∃ x ∈ exactSlice X F t, z = a x)

/-- Equation (18.2) (Affine price bound). When the intercept is zero or tight
at an exact point, the pair is a certificate precisely when the intercept is
nonnegative and the affine price bounds a at every level congruent to t. -/
theorem affinePriceBound {n k₀ : ℕ} (F : Matrix (Fin k₀) (Fin n) ℤ) (t : Fin k₀ → ℤ)
    (p ℓ u : Fin n → ℤ) (h : ℓ ≤ u) (X : Set (Fin n → ℤ)) (hX : X ⊆ Set.Icc ℓ u)
    (j : ℕ) (hj : 1 ≤ j) (z : ℚ) («λ» : Fin k₀ → ℚ)
    (htight : z = 0 ∨ ∃ x ∈ exactSlice X F t, z = refinedProfit p ℓ u x) :
    ExactPriceCertificate X F t (refinedProfit p ℓ u) j z «λ» ↔
      0 ≤ z ∧ ∀ x ∈ X, (∀ i, (j : ℤ) ∣ (F *ᵥ x - t) i) →
        (refinedProfit p ℓ u x : ℚ) ≤ z + «λ» ⬝ᵥ intVec ℚ (F *ᵥ x - t) := by
  sorry

/-- Proposition 18.5. At the promised modulus M (j₀), every mixture on X_M of mean
level t (τ) has mean refined profit at most the refined profit of some exact point. -/
def ExactMixtures (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ)
    (a : (Fin n → ℤ) → ℤ) (M : ℕ) : Prop :=
  ∀ {r : ℕ} (x : Fin r → Fin n → ℤ) (w : Fin r → ℝ),
    Mixture (atModulus X F t M) F t x w →
      ∃ y ∈ exactSlice X F t, (∑ i, w i * a (x i)) ≤ (a y : ℝ)

/-- Proposition 18.5. A false tag reports emptiness and carries an unused false bit.
A true tag carries a maximizer of the given integral linear objective. -/
def MaxReply (Y : Set (Fin n → ℤ)) (c : Fin n → ℤ) (reply : Value) : Prop :=
  (Y = ∅ ∧ reply = .pair (.bit false) (.bit false)) ∨
    ∃ x ∈ Y, reply = .pair (.bit true) (.integerVector x) ∧ ∀ y ∈ Y, c ⬝ᵥ y ≤ c ⬝ᵥ x

/-- Proposition 18.5. A true request supplies j ≥ 1 and an integral objective
on Xⱼ. A false request tests membership of one integer vector in X. -/
def PricingRequest (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ)
    (optimize : Bool) (query reply : Value) : Prop :=
  if optimize then
    ∃ (j : ℕ) (c : Fin n → ℤ), 1 ≤ j ∧
      query = .pair (.bit true) (.pair (.idx j) (.integerVector c)) ∧
      MaxReply (atModulus X F t j) c reply
  else
    ∃ x : Fin n → ℤ, query = .pair (.bit false) (.integerVector x) ∧
      reply = .bit (decide (x ∈ X))

/-- Proposition 18.5. Use the same program and replies with each of two counts.
The machine cannot inspect its counters. True counts optimizations, false counts
membership tests. Both charges include the words of every request and reply. -/
def pricingOracle (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ)
    (countOptimizations : Bool) (query : Value) (cost : Cost) (reply : Value) : Prop :=
  ∃ opt : Bool, PricingRequest X F t opt query reply ∧
    cost = { Cost.answer query reply with calls := if opt = countOptimizations then 1 else 0 }

/-- Proposition 18.5. The explicit input omits X, |FX| and the promised modulus M. -/
def sliceInput (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ) (p ℓ u : Fin n → ℤ) : Value :=
  .pair (.integerMatrix F) (.pair (.integerVector t)
    (.pair (.integerVector p) (.pair (.integerVector ℓ) (.integerVector u))))

/-- Proposition 18.5 and Corollary 1.4. Return the least positive modulus m (j*)
with an exact certificate, its intercept z (λ₀) and all rational multipliers. Zero
certifies emptiness, and any exact point attaining z maximizes the original profit. -/
def PriceReply (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ)
    (p ℓ u : Fin n → ℤ) (m : ℕ) (out : Value) : Prop :=
  let a := refinedProfit p ℓ u
  ∃ (z : ℚ) («λ» : Fin k → ℚ), out = .pair (.idx m) (.pair (.rat z) (.rats «λ»)) ∧
    1 ≤ m ∧ ExactPriceCertificate X F t a m z «λ» ∧
    (∀ j : ℕ, 1 ≤ j → ∀ b μ', ExactPriceCertificate X F t a j b μ' → m ≤ j) ∧
    (z = 0 → exactSlice X F t = ∅) ∧
    ∀ x ∈ exactSlice X F t, z = a x → ∀ y ∈ exactSlice X F t, p ⬝ᵥ y ≤ p ⬝ᵥ x

/-- Proposition 18.5 and Appendix A. Bound the words of each value held during the search.
The relation `visit` contains the initial invocation and is closed under every subprogram
invoked for any legal replies. Check both arguments and results, even those later discarded.
Expanding composite code exposes its internal values. A counted loop reaches its next body
input after any legal prefix of iterations. An index i uses i + 1 words even inside a vector. -/
def PricingWordBound (call : Value → Cost → Value → Prop) (program : Program) (input : Value)
    (limit : ℕ) : Prop :=
  let run := fun p x y ↦ ∃ ops, PricingOperations call p x ops y
  ∃ visit : Program → Value → Prop, visit program input ∧
    ∀ p x, visit p x → x.words ≤ limit ∧ (∀ y, run p x y → y.words ≤ limit) ∧
      match p with
      | .code c => ∀ q, pricingControl c = some q → visit q x
      | .pair a b => visit a x ∧ visit b x
      | .comp a b => visit a x ∧ ∀ y, run a x y → visit b y
      | .branch test a b =>
          visit test x ∧ ∀ d : Bool, run test x (.bit d) → visit (if d then a else b) x
      | .tab count body =>
          visit count x ∧ ∀ n, run count x (.idx n) → ∀ i < n, visit body (.pair x (.idx i))
      | .loop count init body =>
          visit count x ∧ visit init x ∧ ∀ n, run count x (.idx n) →
            ∀ i < n, ∀ y : ℕ → Value, run init x (y 0) →
              (∀ j < i, run body (.pair x (.pair (.idx j) (y j))) (y (j + 1))) →
              visit body (.pair x (.pair (.idx i) (y i)))
      | .whileLoop test body =>
          visit test x ∧ (run test x (.bit true) →
            visit body x ∧ ∀ y, run body x y → visit (.whileLoop test body) y)

/-- Proposition 18.5 (Least modulus for affine pricing). Given the mixture promise at an
unknown M (j₀), find the least successful m (j*), certify it by (18.2) and optimize on X₌.
Every queried modulus j satisfies j ≤ M. The search uses at most |FX| + m optimizations,
m membership tests and Npr^(k₀ + c) arithmetic operations for Npr = n + |FX| + m + k₀ + 2.
Each value uses at most Npr^d words, so every index is strictly below Npr^d. One can enumerate
square systems by storing at most k₀ + 1 row indices and keeping only the best solution so far.
The total charge is at most (Npr^(k₀ + 1) + 2)^d.
Register lengths are polynomial in the input size and log(m + 1), as are index lengths
since |FX| is at most the number of integral points in the input box. The constants c, d and e
are absolute. The program sees neither the counting flag nor the modulus bounds. -/
theorem leastModulusForAffinePricing :
    ∃ (program : Program) (c d e : ℕ), ∀ (k₀ : ℕ) {n : ℕ} (F : Matrix (Fin k₀) (Fin n) ℤ)
      (t : Fin k₀ → ℤ) (p ℓ u : Fin n → ℤ) (X : Set (Fin n → ℤ)) (M : ℕ),
      ℓ ≤ u → X ⊆ Set.Icc ℓ u → 1 ≤ M → ExactMixtures X F t (refinedProfit p ℓ u) M →
      let levels := (F.mulVec '' X).ncard
      let input := start (sliceInput F t p ℓ u)
      ∀ countOptimizations : Bool,
        let call := fun query cost reply ↦
          pricingOracle X F t countOptimizations query cost reply ∧
            ∀ (j : ℕ) (v : Value), query = .pair (.bit true) (.pair (.idx j) v) → j ≤ M
        withOracle call program input fun cost out ↦
          ∃ (m : ℕ) (price answer : Value), out = .pair price answer ∧
            m ≤ M ∧ PriceReply X F t p ℓ u m price ∧ MaxReply (exactSlice X F t) p answer ∧
            cost.calls ≤ (if countOptimizations then levels + m else m) ∧
            let Npr := n + levels + m + k₀ + 2
            (∀ ops, PricingOperations call program input ops out → ops ≤ Npr^(k₀ + c)) ∧
            PricingWordBound call program input (Npr^d) ∧
            cost.time ≤ (Npr^(k₀ + 1) + 2)^d ∧
            cost.bits ≤ (n + k₀ + input.width + m.size + 2)^e := by
  sorry

/-! ## 18.4. Splitting in the proof of Theorem C -/

/-- Claim 18.A (Splitting in the proof of Theorem C). Let the rows of Θ (Θᵀ in the paper)
form a lattice basis of Rᗮ. Take any extension by k₀ ≥ 1 rows F to a lattice basis of Zᗮ.
If z ∈ Rℤ has level Fz = aζ with ζ primitive and a ≥ 1, it splits conformally into vectors
of Rℤ of levels jζ with 1 ≤ j ≤ B. The bound B depends only on D, h and q. Short rows F
are needed only to bound the number of levels in the pricing algorithm. -/
theorem splittingInTheoremC (D h q : ℕ) (hD : 1 ≤ D) :
    ∃ B : ℕ, ∀ {n m k₀ : ℕ} (S : TUBlocks n) (useKernel : Bool) (Z : RationalSpace (Fin n))
      (Θ : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k₀) (Fin n) ℤ),
      S.System → S.Independent → S.linkGraph.PackingAtMost q →
      let R := S.space useKernel
      Z ≤ R → finrank ℚ R - finrank ℚ Z ≤ h → μ Z ≤ D →
      1 ≤ k₀ → LatticeBasis Θᵀ (dual R) → LatticeBasis (Θ.fromRows F)ᵀ (dual Z) →
      SplittingBound (lattice R) F B := by
  sorry

/-! ## 18.5. Least-modulus pricing for the box problem -/

namespace Slices

variable (S : Slices n) (B : Box n) (L R : RationalSpace (Fin n))

/-- Corollary 1.4. X on slice i uses the translate vᵢ + R and the original
group equation on the whole point, even when R has both kinds of factors. -/
def X (i : Fin S.count) : Set (Fin n → ℤ) :=
  {y | intVec ℚ y - (S.v i).val ∈ R ∧ S.ℓ ≤ y ∧ y ≤ S.u ∧ label B.labels y = B.labels.r}

/-- Corollary 1.4. K depends only on D. The exact slices are pairwise disjoint
and their union is precisely the remaining feasible set. Empty slices are allowed. -/
def Partitions (K : ℕ) : Prop :=
  -- The coordinate bijection lists the nonempty sides, false for row space and true for kernel.
  Function.Injective S.blocks.useKernel ∧ (∀ i, (S.blocks.system i).System) ∧
    (∀ x, x ∈ R ↔ ∀ i, (fun j ↦ x (S.blocks.coord ⟨i, j⟩)) ∈
      (S.blocks.system i).space (S.blocks.useKernel i)) ∧
    S.k ≤ K ∧ (∀ i j, (S.F i j).natAbs ≤ K) ∧
    (∀ i, (S.v i).val - B.y₀.val ∈ L) ∧
    let slice := fun i ↦ exactSlice (S.X B R i) S.F (S.t i)
    Pairwise (fun i j ↦ Disjoint (slice i) (slice j)) ∧
    (⋃ i, slice i) = {y | B.Feasible L y ∧ S.ℓ ≤ y ∧ y ≤ S.u}

/-- Corollary 1.4. For each request, `argumentCost` charges for assembling the slice data,
group labels, slice index and query. Add the oracle-free solver's execution and the cost of
the request and reply. Only optimization on a relaxation increments the call count. -/
def chargedRequest (i : Fin S.count) (solve : Program) (query : Value) (cost : Cost)
    (reply : Value) : Prop :=
  ∃ (opt : Bool) (run : Cost), PricingRequest (S.X B R i) S.F (S.t i) opt query reply ∧
    solve.Exec (start (.pair S.output (.pair B.labels.input (.pair (.idx i.val) query))))
      run reply ∧ run.calls = 0 ∧
    cost = ((S.argumentCost B i query).join run).join
      { Cost.answer query reply with calls := if opt then 1 else 0 }

end Slices

/-- Corollary 1.4 (Least-modulus pricing for the box problem), proved in Section 18.5.
Preparation reads the space presentation, endpoint mask and box data. A false bit reports
infeasibility. A true tag precedes the narrowed box and polynomially many possibly empty slices
partitioning the remaining feasible set. Bounds on dist L R, the row count of F and its absolute
entries depend only on D. Per slice, at most |FX| + m linear optimizations yield the least modulus
m ≤ M and an exact certificate. M depends only on D and g. All stages are strongly polynomial. -/
theorem leastModulusPricingForBoxProblem (D : ℕ) (hD : 1 ≤ D) :
    ∃ K : ℕ, ∀ g : ℕ, 1 ≤ g → ∃ (M d e : ℕ) (prepare search solve : Program),
      ∀ {n r : ℕ} (L : RationalSpace (Fin n)) (A : Presentation n r) (B : Box n),
        A.Describes L → μ L ≤ D → B.labels.m ≤ g →
        let input := B.problemInput A
        StrongRun prepare d e (n + r) input fun out ↦
          (out = .bit false ∧ B.Correct L .infeasible) ∨
          ∃ (S : Slices n) (R : RationalSpace (Fin n)), out = .pair (.bit true) S.output ∧
            S.Narrows B L (2 * (n + g) * D) ∧ dist L R ≤ K ∧
            S.Partitions B L R K ∧ S.count ≤ (n + 2)^d ∧
            ∀ i : Fin S.count,
              withOracle (S.chargedRequest B R i solve) search
                (start (sliceInput S.F (S.t i) S.p S.ℓ S.u)) fun cost price ↦
                  ∃ m ≤ M, PriceReply (S.X B R i) S.F (S.t i) S.p S.ℓ S.u m price ∧
                    cost.calls ≤ (S.F.mulVec '' S.X B R i).ncard + m ∧
                    cost.time ≤ (n + r + 2)^d ∧
                    cost.bits ≤ (n + r + (start input).width + 2)^e := by
  sorry

end GroupOptimization.DeltaModularIP.StableBox
