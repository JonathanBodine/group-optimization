import Mathlib
import Challenges.GroupConstrainedIP.Lemmas.Subruns
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.TableData
import Challenges.GroupConstrainedIP.Lemmas.BallData
import Challenges.GroupConstrainedIP.Lemmas.PackingData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open ResiduePatterns Ports GainGraphs NetworkOpt

variable {G : Type} [AddCommGroup G] [Fintype G] {n e k m : ℕ}

/-- Claim 9.A. Apply (2.1) to the cleared arc and entry costs. The initial capacities
determine the base before the later caps of Section 9.1. There are e encoded arc counts.
For arc j in the paper, the zero-based exponent i.val is j − 1. -/
def DigitCosts (P : TableGraph G n e k) (u : Vec ℤ e) :=
  let b₀ : ℚ := 2 + ∑ i, (u i : ℚ)
  (∀ i, ∃ c : ℕ, P.price.val i = b₀ ^ e * c + b₀ ^ i.val) ∧
  ∀ j i, ∃ c : ℕ, ((P.table j).row i).c = b₀ ^ e * c

/-- Claim 9.A. Residual assumptions, including the distinguishing effect of (2.1).
The zero balances are part of ResidualFlow. -/
def Residual (P : TableGraph G n e k) (m : ℕ) :=
  2 ≤ Fintype.card G ∧ Fintype.card G ≤ m ∧ P.Valid ∧
  Function.Injective (fun ji : Fin k × Fin 3 ↦ P.terminals ji.1 ji.2) ∧
  P.lo = 0 ∧ 0 ≤ P.hi ∧ DigitCosts P P.hi ∧ (∀ i, 0 < P.price.val i) ∧
  (∀ j, (P.table j).offers 0 0 0 ∧ ∀ i, 0 ≤ ((P.table j).row i).c) ∧
  (∀ X, ResidualFlow P X → totalLabel P X = P.target → 0 < P.cost X) ∧
  ∀ X Y, ResidualFlow P X → ResidualFlow P Y →
    (P.cost X = P.cost Y → X.x = Y.x) ∧ (X.x = Y.x → X.q = Y.q)

/-- Claim 9.A. The success flag carries the answer to the original problem. -/
def SolvedFlow (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (b : Vec ℤ n) (out : Value) :=
  ∃ y, out = .pair (.bit true) y ∧ FlowOptimum g P b y

/-- Claim 9.A and Appendix F.3. Subtract the cost of the ordinary optimum, clear
denominators with a common positive factor and append the residual arc counts as in
(2.1). Use the capacities before capping. The multipliers cancel by balance. -/
def ResidualCost {n' e' k' : ℕ} (R : TableGraph G n' e' k')
    (Y : TableAssignment G e' k') (base original : ℚ) (factor : ℕ) :=
  let b₀ : ℚ := 2 + ∑ i, (R.hi i : ℚ)
  ∃ c : ℕ, (c : ℚ) = factor * (original - base) ∧
    R.cost Y = b₀ ^ e' * c + ∑ i, b₀ ^ i.val * (Y.x i : ℚ)

/-- Claim 9.A. Recover every feasible residual assignment at the original price
given by removing the digits and undoing the common cost factor. X₀ minimizes the
ordinary cost before imposing the label. The same recovery program handles all Y. -/
def PriceRecovery {n' e' k' : ℕ} (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (b : Vec ℤ n) (R : TableGraph G n' e' k') (recover : Value → (Value → Prop) → Prop) :=
  ∃ (X₀ : TableAssignment G e k) (factor : ℕ), Ordinary P (.inl b) 0 X₀ ∧
    (∀ X, Ordinary P (.inl b) 0 X → P.cost X₀ ≤ P.cost X) ∧ 0 < factor ∧
    ∀ Y, Labelled R (.inl 0) 0 Y →
      recover (withResult (flowOutput g Y)) fun result ↦
        ∃ X, result = withResult (flowOutput g X) ∧ Labelled P (.inl b) 0 X ∧
          ResidualCost R Y (P.cost X₀) (P.cost X) factor

/-- Claim 9.A. The reduction flag carries recovery data and a zero-balance instance.
The size bound includes the leading 2 of Appendix F. A single charged postprocessor
decodes every feasible target candidate before comparison, including nonoptima.
On optimal replies and infeasibility reports it solves the original problem. -/
def ReducedFlow (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (b : Vec ℤ n) (m C : ℕ) (post : ICode) (d f coeff : ℕ) (out : Value) :=
  ∃ (n' e' k' : ℕ) (R : TableGraph G n' e' k') (memory : Value),
    out = .pair (.bit false) (.pair memory (R.input g)) ∧ Residual R m ∧
    2 + R.dimensions ≤ C * (2 + P.dimensions) ∧
    (FlowOptimum g R 0 noResult ↔ FlowOptimum g P b noResult) ∧
    let recover := fun y ↦
      let input := Value.pair (P.input g) (.integerVector b)
      let data := Value.pair input (.pair memory y)
      fun accept ↦ Runs post d f data.words data accept coeff
    -- Optimal replies and infeasibility solve the original problem.
    (∀ y, FlowOptimum g R 0 y → recover y (FlowOptimum g P b)) ∧
    -- Feasible replies, including nonoptimal ones, preserve the price identity.
    PriceRecovery g P b R recover

/-- Claim 9.A (Residual problem). In a nontrivial call of Theorem 9.1, solve or reduce
to zero balances, disjoint triples of distinct terminals, zero arc lower bounds, positive
arc costs and nonnegative table costs with Cⱼ(0,0) = 0. The digits distinguish arc counts,
which determine the traces. Target assignments cost strictly more than zero. Preserve
feasibility and decode every feasible target assignment with its original cost,
taking residual optima to original optima. Private terminals and residual arcs
increase the size by at most an absolute constant factor C. The cost coefficient for
preparation and recovery may depend on G, as in Lemma 4.6. -/
theorem residualProblem :
    ∃ (pre post : ICode) (C : ℕ) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ m : ℕ,
      let d := time m
      let f := bits m
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ coeff : ℕ,
        ∀ (g : Fin (Fintype.card G) ≃ G) {n e k : ℕ} (P : TableGraph G n e k) (b : Vec ℤ n),
          2 ≤ Fintype.card G → Fintype.card G ≤ m → P.Valid →
          let input := Value.pair (P.input g) (.integerVector b)
          Runs pre d f P.dimensions input (fun out ↦
            SolvedFlow g P b out ∨ ReducedFlow g P b m C post d f coeff out) coeff := by
  sorry

/-- Section 9.1. The tie-break counts tables, not increments. -/
def zeroLabels (X : TableAssignment G e k) :=
  (Finset.univ.filter fun j ↦ X.q j = 0 ∧ X.h j ≠ 0).card

/-- Section 9.1. Among optima choose X minimizing the number of nonzero labels at trace zero. -/
def Chosen (P : TableGraph G n e k) (X : TableAssignment G e k) :=
  ResidualFlow P X ∧ totalLabel P X = P.target ∧
  ∀ Y, ResidualFlow P Y → totalLabel P Y = P.target →
    P.cost X ≤ P.cost Y ∧ (P.cost X = P.cost Y → zeroLabels X ≤ zeroLabels Y)

/-- Section 4.1. A transfer is the trace eᵢ − eⱼ. -/
def transfer (i j : Fin 3) : Triple :=
  fun l ↦ (if i = l then 1 else 0) - (if j = l then 1 else 0)

/-- Lemma 9.2. Index the original arcs and the separate positions in each splitting list.
Zero-trace positions carry no arc and must be unused in the cycles. -/
abbrev StepIndex (U : Fin k → Changes G) (e : ℕ) :=
  Fin e ⊕ (Σ j, Fin (U j).n)

/-- Lemma 9.2. A nonzero increment is directed from the positive terminal to the negative. -/
def RepresentsSteps (P : TableGraph G n e k) (U : Fin k → Changes G)
    (D : GainMultidigraph (Fin n) (StepIndex U e) G) :=
  (∀ i, D.tail (.inl i) = P.D.tail i ∧ D.head (.inl i) = P.D.head i ∧
    D.gain (.inl i) = P.D.gain i) ∧
  ∀ j i, (U j).step i ≠ 0 → ∃ a b, (U j).step i = transfer a b ∧
    D.tail (.inr ⟨j,i⟩) = P.terminals j a ∧ D.head (.inr ⟨j,i⟩) = P.terminals j b ∧
    D.gain (.inr ⟨j,i⟩) = (U j).label i

/-- Lemma 9.2 (i). Multiplicity of original arc i among the cycle arcs. -/
def arcUnits {U : Fin k → Changes G} (arcs : List (StepIndex U e)) (i : Fin e) : ℤ :=
  arcs.count (.inl i)

/-- Lemma 9.2 (i). Multiplicity of position i in table j's splitting list.
The index records the position even for two identical increments. -/
def incrementUnits {U : Fin k → Changes G} (arcs : List (StepIndex U e))
    (j : Fin k) (i : Fin (U j).n) := arcs.count (.inr ⟨j,i⟩)

/-- Lemma 9.2 (Cycles of the chosen optimum), parts (i) and (ii). In each table the
increment costs sum to at most the chosen cost. The nonzero transfers and original arc
units split into at most |G| − 1 simple cycles, each meeting each table at most once.
At most |G| − 1 tables have nonzero label at zero trace. Arc counts and absolute trace
coordinates are at most m − 1. -/
theorem cyclesOfChosenOptimum :
    ∀ (P : TableGraph G n e k) X, Residual P m → Chosen P X →
      ∀ U : Fin k → Changes G,
        (∀ j, Split (P.table j) ⟨0,0,0⟩ ⟨X.q j,X.h j,X.c j⟩ (U j)) →
        (∀ j, ∃ c : Vec ℚ (U j).n,
          (∀ i, (P.table j).offers ((U j).step i) ((U j).label i) (c i)) ∧
          (∑ i, c i) ≤ X.c j) ∧
        (∃ (D : GainMultidigraph (Fin n) (StepIndex U e) G) (cs : List (SimpleCycle D)),
          RepresentsSteps P U D ∧ cs.length ≤ Fintype.card G - 1 ∧
          let arcs := cs.flatMap fun C ↦ C.arcs
          (∀ i, arcUnits arcs i = X.x i) ∧
          (∀ j i, incrementUnits arcs j i = if (U j).step i = 0 then 0 else 1) ∧
          ∀ C ∈ cs, ∀ j, (∑ i, incrementUnits C.arcs j i) ≤ 1) ∧
        zeroLabels X ≤ Fintype.card G - 1 ∧
        (∀ i, X.x i ≤ ↑(m-1)) ∧ ∀ j i, (X.q j i).natAbs ≤ m-1 := by
  sorry

/-- Section 9.1 after Lemma 9.2. Cap each residual arc capacity at m − 1. -/
def cappedUpper (u : Vec ℤ e) (m : ℕ) : Vec ℤ e :=
  fun i ↦ min (u i) (↑(m-1) : ℤ)

/-- Section 9.1. Keep exactly the entries in the smaller trace box, at the original
costs. The order of the surviving entries in the table is immaterial. -/
def TraceRestriction (original restricted : Table G) (m : ℕ) :=
  ∀ q h c, restricted.offers q h c ↔ original.offers q h c ∧ ∀ i, (q i).natAbs ≤ m-1

/-- Section 9.1. Capping preserves the labelled graph, arc prices, lower bounds,
terminals and target. Equal prices may use different fraction representations. -/
def SameResidualData (R P : TableGraph G n e k) :=
  P.D = R.D ∧ P.price.val = R.price.val ∧ P.lo = R.lo ∧
  P.terminals = R.terminals ∧ P.target = R.target

/-- Section 9.1 after Lemma 9.2. Only capacities and trace boxes change.
The distinguishing costs still use the base computed from R.hi. -/
def Capped (P : TableGraph G n e k) (m : ℕ) :=
  ∃ R : TableGraph G n e k, Residual R m ∧ SameResidualData R P ∧
    P.hi = cappedUpper R.hi m ∧ ∀ j, TraceRestriction (R.table j) (P.table j) m

/-- Section 9.1. A local improvement needs at least two terminals in the region. -/
def Majority (P : TableGraph G n e k) (S : Set (Fin n)) (j : Fin k) :=
  2 ≤ (Finset.univ.filter fun i ↦ P.terminals j i ∈ S).card

/-- Lemma 9.3. Drop the label constraint, change only internal arcs and majority tables,
and require old and new trace coordinates to vanish outside S at changed tables. -/
def Improvement (P : TableGraph G n e k) (X : TableAssignment G e k) (S : Set (Fin n)) :=
  ∃ Y, ResidualFlow P Y ∧ P.cost Y < P.cost X ∧
    (∀ i, X.x i ≠ Y.x i → P.D.tail i ∈ S ∧ P.D.head i ∈ S) ∧
    ∀ j, (X.q j,X.h j) ≠ (Y.q j,Y.h j) → Majority P S j ∧
      ∀ i, P.terminals j i ∉ S → X.q j i = 0 ∧ Y.q j i = 0

/-- Lemma 9.3 (Disjoint improvements). At the chosen optimum no |G| disjoint vertex sets
all admit a local improvement. -/
theorem disjointImprovements :
    ∀ (P : TableGraph G n e k) X, Capped P m → Chosen P X →
      ∀ S : Fin (Fintype.card G) → Set (Fin n),
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) → ¬∀ i, Improvement P X (S i) := by
  sorry

/-- Equation (9.1). The exponent range is the ceiling of the base-two logarithm. -/
def Estimate (P : TableGraph G n e k) (m : ℕ) (zHat : ℚ) :=
  ∃ c : ℚ, 0 < c ∧ ((∃ i, P.price.val i = c) ∨ (∃ j i, ((P.table j).row i).c = c)) ∧
    ∃ i ≤ Nat.clog 2 (1+m*e+k), zHat = 2^i*c

/-- Equation (9.2). Scale denominator for a cost estimate. -/
def α (m κ : ℕ) := 4*(2^m*Ξ₁ m κ + 3*m + 1)

/-- Equation (9.2). Bound on the number of entries at a table. -/
def Z (m : ℕ) := m*(2*m-1)^3

/-- Equation (9.2). The low cost threshold τ. -/
def τ (m : ℕ) (a : ℚ) := δ*a / 2^(Z m+1)

/-- Section 9.2. Sum of the cheap zero-trace label sets for a selection of tables. -/
def corrections (P : TableGraph G n e k) (a : ℚ) (S : Finset (Fin k)) :=
  {g | ∃ h : Fin k → G, g = ∑ j ∈ S, h j ∧
    ∀ j ∈ S, ∃ c, (P.table j).offers 0 (h j) c ∧ c < 3*a}

/-- Section 9.2. Greedily reserve a table exactly when its addition enlarges the sumset. -/
def Reserved (P : TableGraph G n e k) (a : ℚ) (reserved : Finset (Fin k)) (H : AddSubgroup G) :=
  (∀ j, j ∈ reserved ↔ corrections P a (Finset.Iio j) ≠ corrections P a (Finset.Iic j)) ∧
  let Y := corrections P a Finset.univ
  ∀ g, g ∈ H ↔ (∀ h, (h ∈ Y ↔ h + g ∈ Y))

/-- Section 9.2. One priced and labelled arc of the test graph. -/
structure TestArc (G : Type) (n : ℕ) where
  tail : Fin n
  head : Fin n
  label : G
  cost : ℚ

/-- Section 9.2. The indexed arcs of a priced graph, with multiplicities. -/
def testArc (P : PricedGraph G n e) (i : Fin e) : TestArc G n :=
  ⟨P.D.tail i, P.D.head i, P.D.gain i, P.price.val i⟩

/-- Section 9.2. An entry with a unit transfer from the positive to the negative
terminal contributes its label and price. Keep parallel arcs separately. -/
def eligibleTransfers (P : TableGraph G n e k) (a : ℚ) (j : Fin k) : Multiset (TestArc G n) :=
  Finset.univ.val.bind fun i ↦
    let w := (P.table j).row i
    let eligible := fun t : Fin 3 × Fin 3 ↦ w.c < a ∧ t.1 ≠ t.2 ∧ w.q = transfer t.1 t.2
    (Finset.univ.filter eligible).val.map fun t ↦
      ⟨P.terminals j t.1, P.terminals j t.2, w.h, w.c⟩

/-- Lemma 9.4. Concatenate the positive-capacity arcs and eligible transfers of the
unreserved tables. Multiset equality allows arbitrary numbering. -/
def TestGraph {f : ℕ} (P : TableGraph G n e k) (a : ℚ) (reserved : Finset (Fin k))
    (D : PricedGraph G n f) :=
  let base := (Finset.univ.filter fun i ↦ 0 < P.hi i).val.map (testArc P.toPricedGraph)
  let steps := (reservedᶜ).val.bind (eligibleTransfers P a)
  Finset.univ.val.map (testArc D) = base + steps

/-- Section 9.2. The data around a surviving or proposed estimate. -/
def TestData {f : ℕ} (P : TableGraph G n e k) (m κ : ℕ) (zHat : ℚ)
    (reserved : Finset (Fin k)) (H : AddSubgroup G) (D : PricedGraph G n f) :=
  Capped P m ∧ Wall.PackingGainsAfterDeletion.{0,0,0} m κ ∧ Estimate P m zHat ∧
    Reserved P (zHat / α m κ) reserved H ∧ TestGraph P (zHat / α m κ) reserved D

/-- Lemma 9.4 (Decoding a packing). A packing in the specified coset decodes to an
assignment of label r with additive loss at most 3ma. -/
theorem decodingPacking :
    ∀ (P : TableGraph G n e k) (m κ f : ℕ) zHat reserved H (D : PricedGraph G n f),
      TestData P m κ zHat reserved H D → ∀ C : CyclePacking D.D, C.totalGain - P.target ∈ H →
        ∃ X, ResidualFlow P X ∧ totalLabel P X = P.target ∧
          P.cost X ≤ ((Toll.uses C).map D.price.val).sum + 3*m*(zHat / α m κ) := by
  sorry

/-- Section 9.2. Supply an estimate with the reserved mask and the resulting test graph. -/
def estimateInput {f : ℕ} (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (zHat : Fractions 1) (reserved : Finset (Fin k)) (H : AddSubgroup G) (D : PricedGraph G n f) :=
  Value.pair (P.input g) (.pair (.fractions zHat)
    (.pair (.mask reserved) (.pair (subgroupInput g H) (.pricedGraph g D))))

/-- Claim 9.B (Testing a cost estimate). Under (9.1)–(9.2) in the proof of Theorem 9.1,
discard an estimate or return a proper subgroup containing H and vertex lengths of total
at most Ξ₂ charging every closed walk outside that subgroup at least one. Never discard
a two-approximation. -/
theorem testingCostEstimate :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ m κ : ℕ,
      let d := time (m,κ)
      let b := bits (m,κ)
      ∀ (G : Type) [AddCommGroup G] [Fintype G]
      (g : Fin (Fintype.card G) ≃ G) {n e k f : ℕ} (P : TableGraph G n e k)
      (zHat : Fractions 1) reserved H (D : PricedGraph G n f),
      TestData P m κ (zHat.val 0) reserved H D →
      let data := estimateInput g P zHat reserved H D
      Runs q d b P.dimensions (packingInput m κ data) fun out ↦
        (out = noResult ∧ ∀ X, Chosen P X →
          ¬(P.cost X ≤ zHat.val 0 ∧ zHat.val 0 ≤ 2*P.cost X)) ∨
        ∃ (L : AddSubgroup G) (y : Fractions n), H ≤ L ∧ L ≠ ⊤ ∧
          out = withResult (.pair (subgroupInput g L) (.fractions y)) ∧
          Charges D (zHat.val 0 / α m κ) L (Ξ₂ m κ) y.val := by
  sorry

/-- Appendix F.2. Arc budget lost when forming pieces. -/
def Ξ₃ (Θ : ℚ) := ⌈Θ / δ⌉₊

/-- Appendix F.2. Number of pairs in the cover. -/
def Ξ₄ (m : ℕ) (Θ : ℚ) := 2*m*(Ξ₃ Θ+m)

/-- Appendix F.2. Number of exceptional occurrences. -/
def Ξ₅ (m : ℕ) (Θ : ℚ) := Ξ₃ Θ + Ξ₄ m Θ

/-- Lemma 9.5. Encode m and Θ explicitly. Extra arcs, cycles and the family I are absent. -/
def coverInput (D : NetworkOpt.Digraph Unit n e) (d : Fractions e) (m : ℕ) (Θ : Fractions 1) :=
  Value.pair (.pair (.idx m) (.fractions Θ)) (.pair (.idx n)
    (.pair (.vec e fun i ↦ .endpoints (D.tail i,D.head i)) (.fractions d)))

/-- Appendix F.2. Try δ and the distance breakpoints of each closed ball.
For a backward ball the distance runs from the vertex to v. -/
def CandidateRadius {H : Type} {f : ℕ} (D : NetworkOpt.Digraph H n f) (d : Vec ℚ f)
    (p : BallPair n) (forward : Bool) :=
  let r := if forward then p.plus else p.minus
  let reaches := fun x t ↦ if forward then NearBy D d p.u x t else NearBy D d x p.v t
  δ ≤ r ∧ r ≤ 2*δ ∧ (r = δ ∨ ∃ x, reaches x r ∧ ∀ t, reaches x t → r ≤ t)

/-- Lemma 9.5 and Claim 9.C. These restrictions apply to every list tried, independently
of the family and cycles. Each pair has forward distance at most δ and two legal radii. -/
def CandidateList {H : Type} {f : ℕ} (D : NetworkOpt.Digraph H n f) (d : Vec ℚ f)
    (limit : ℕ) (ps : List (BallPair n)) :=
  ps.length ≤ limit ∧ ∀ p ∈ ps, NearBy D d p.u p.v δ ∧ ∀ b, CandidateRadius D d p b

/-- Lemma 9.5 (i)–(iii). For a given hidden family and collection of cycles,
some enumerated list satisfies all three bounds. Count occurrences with multiplicity,
including occurrences of the extra unit-length arcs of A. -/
def CoversCollection {f : ℕ} (D : NetworkOpt.Digraph Unit n e) (d : Vec ℚ e)
    (m : ℕ) (Θ : ℚ) (lists : List (List (BallPair n))) (I : Set (Set (Fin n)))
    (A : NetworkOpt.Digraph Unit n f) (w : Vec ℚ f) (cs : List (SimpleCycle A)) :=
  let arcs := cs.flatMap fun C ↦ C.arcs
  let occ : List (Occurrence n) := arcs.map fun i ↦ ⟨A.tail i, A.head i, w i⟩
  (arcs.map w).sum ≤ Θ →
    ∃ ps ∈ lists,
      (∀ p ∈ ps, GoodPair D d I p) ∧
      exceptions D d ps occ ≤ Ξ₅ m Θ ∧
      (∀ p ∈ ps, ∀ b, crossings (balls D d p b) occ ≤ 2*Ξ₃ Θ)

/-- Lemma 9.5 (Cover by pairs of balls). The program sees only the weighted D, m and Θ.
It enumerates lists of at most Ξ₄ pairs. For every admissible hidden family and collection
of cycles, one of these lists satisfies (i)–(iii). Each pair has return distance at most 5δ
or S(u,v) outside the family. Except for at most Ξ₅ occurrences, each arc has length at
most δ and both ends in one pair's intersection. At most 2Ξ₃ occurrences cross each ball.
Count extra arcs too. The bounds of Appendix F.2 are shared with Claim 9.C.
Only m and Θ enter the degree bounds. -/
theorem coverByPairsOfBalls :
    EffectiveBound (fun _ ↦ Ξ₃) ∧ EffectiveBound Ξ₄ ∧ EffectiveBound Ξ₅ ∧
    ∃ (q : ICode) (time bits : ℕ → ℚ → ℕ), EffectiveBound time ∧ EffectiveBound bits ∧
    ∀ (m : ℕ) (Θ : ℚ), 1 ≤ m → 0 ≤ Θ →
      ∀ {n e : ℕ} (D : NetworkOpt.Digraph Unit n e) (d : Fractions e) (t : Fractions 1),
        0 ≤ d.val → t.val 0 = Θ →
        Runs q (time m Θ) (bits m Θ) (n+e) (coverInput D d m t) fun out ↦
          ∃ lists : List (List (BallPair n)), out = .ofList (.ofList ballCode) lists ∧
          (∀ ps ∈ lists, CandidateList D d.val (Ξ₄ m Θ) ps) ∧
          ∀ (I : Set (Set (Fin n))), FewDisjoint m I →
          ∀ (f : ℕ) (A : NetworkOpt.Digraph Unit n f) (w : Vec ℚ f) (cs : List (SimpleCycle A)),
            Fits D d.val A w → cs.length ≤ m →
            CoversCollection D d.val m Θ lists I A w cs := by
  sorry

/-- Claim 9.B and Section 9.2. Data for a surviving estimate. The budget and lengths are the ones
returned by Claim 9.B. The optimum X is absent from this input. -/
structure Survivor (P : TableGraph G n e k) (m κ : ℕ) where
  f : ℕ
  D : PricedGraph G n f
  zHat : Fractions 1
  reserved : Finset (Fin k)
  H : AddSubgroup G
  L : AddSubgroup G
  y : Fractions n
  test : TestData P m κ (zHat.val 0) reserved H D
  contains : H ≤ L
  proper : L ≠ ⊤
  charges : Charges D (zHat.val 0 / α m κ) L (Ξ₂ m κ) y.val

variable {κ : ℕ} {P : TableGraph G n e k}

/-- Claim 9.C. List the pairs defining the partition and record the boundary values.
At each remaining table, owner names a vertex of the cell responsible for its choice.
Ignore owner on fixed tables and fill the unfixed positions of fixed with zeros. -/
structure Branch (G : Type) (n e k : ℕ) where
  pairs : List (BallPair n)
  arcs : Finset (Fin e)
  tables : Finset (Fin k)
  owner : Fin k → Fin n
  fixed : TableAssignment G e k

/-! ### Encodings for the partition subroutine

The estimate and the branch are machine data. Their encodings omit the chosen optimum
and the distinction between guessed and forced zeros used only in the analysis. -/

/-- Section 9.4. Encode the survivors without using any information about X. -/
def Survivor.input (T : Survivor P m κ) (g : Fin (Fintype.card G) ≃ G) :=
  Value.pair (estimateInput g P T.zHat T.reserved T.H T.D)
    (.pair (subgroupInput g T.L) (.fractions T.y))

/-- Claim 9.C. Store one owner index per table. Positions for fixed tables are padding
and are ignored. The fixed trace and label determine the cost in the input menu,
so the output omits that cost. -/
def Branch.input (B : Branch G n e k) (g : Fin (Fintype.card G) ≃ G) :=
  Value.pair (.ofList ballCode B.pairs) (.pair (.mask B.arcs)
    (.pair (.mask B.tables) (.pair (.vec k fun j ↦ .idx (B.owner j).val) (flowOutput g B.fixed))))

/-! ### Conditions on a partition

Cell uses the individual ball memberships. Boundary.Describes charges just the guessed
arcs and tables to (9.3). LocalChoice imposes the balances left by the fixed assignments. -/

/-- Equation (9.2). The estimate divided by α. -/
def Survivor.scale (T : Survivor P m κ) := T.zHat.val 0 / α m κ

/-- Equation (8.1) in the graph of the surviving estimate. -/
def Survivor.dist (T : Survivor P m κ) := Toll.arcLength T.D.D T.D.price.val T.scale T.y.val

/-- Section 9.4. A cell consists of all vertices whose membership vector across both
balls of every pair equals that of one representative u. -/
def Cell (T : Survivor P m κ) (B : Branch G n e k) (S : Finset (Fin n)) :=
  ∃ u ∈ S, ∀ x, x ∈ S ↔
    (∀ p ∈ B.pairs, ∀ b, (x ∈ balls T.D.D T.dist p b ↔ u ∈ balls T.D.D T.dist p b))

/-- Section 9.4. A pair covers a cell when both balls contain it. -/
def CoversCell (T : Survivor P m κ) (p : BallPair n) (S : Finset (Fin n)) :=
  ∀ b, (S : Set (Fin n)) ⊆ balls T.D.D T.dist p b

/-- Claim 9.C. The fixed choices satisfy their own bounds. Every remaining arc is
internal to one cell and each remaining table belongs to one cell. LocalChoice
sets outside coordinates to zero, leaving only the total label to combine across
cells. Fixed positions include discarded zero choices. -/
def IndependentCells (T : Survivor P m κ) (B : Branch G n e k) :=
  0 ≤ B.fixed.x ∧ B.fixed.x ≤ P.hi ∧
  (∀ j, (P.table j).offers (B.fixed.q j) (B.fixed.h j) (B.fixed.c j)) ∧
  (∀ i, i ∉ B.arcs → B.fixed.x i = 0 ∧
    ∃ S, Cell T B S ∧ P.D.tail i ∈ S ∧ P.D.head i ∈ S) ∧
  ∀ j, j ∉ B.tables → B.fixed.q j = 0 ∧ B.fixed.h j = 0 ∧
    ∃ S, Cell T B S ∧ B.owner j ∈ S

/-- Claims 9.C and 9.D. A feasible local assignment uses just the unfixed positions
of its cell and has zero trace coordinates outside. Its balances cancel the fixed
outflows at each vertex of the cell. -/
def LocalChoice (P : TableGraph G n e k) (B : Branch G n e k) (S : Finset (Fin n))
    (A : TableAssignment G e k) :=
  let net := fun X : TableAssignment G e k ↦
    P.D.outflow X.x + ∑ j, contribution (P.terminals j) (X.q j)
  0 ≤ A.x ∧ A.x ≤ P.hi ∧
  (∀ i, A.x i ≠ 0 → i ∉ B.arcs ∧ P.D.tail i ∈ S ∧ P.D.head i ∈ S) ∧
  (∀ j, (P.table j).offers (A.q j) (A.h j) (A.c j) ∧
    ((A.q j,A.h j) ≠ (0,0) → j ∉ B.tables ∧ B.owner j ∈ S) ∧
    ∀ i, P.terminals j i ∉ S → A.q j i = 0) ∧
  ∀ x ∈ S, net A x = -net B.fixed x

/-- Section 9.4. Retain X only on unfixed arcs and tables belonging to S. -/
def inCell (P : TableGraph G n e k) (B : Branch G n e k) (S : Finset (Fin n))
    (X : TableAssignment G e k) : TableAssignment G e k :=
  let keep := fun j ↦ j ∉ B.tables ∧ B.owner j ∈ S
  ⟨fun i ↦ if i ∉ B.arcs ∧ P.D.tail i ∈ S ∧ P.D.head i ∈ S then X.x i else 0,
   fun j ↦ if keep j then X.q j else 0, fun j ↦ if keep j then X.h j else 0,
   fun j ↦ if keep j then X.c j else 0⟩

/-- Claim 9.C (a). X agrees with the fixed choices and restricts to a feasible
assignment in each cell. Uncovered cells use only zero counts and entries (0,0). -/
def PreservesAssignment (T : Survivor P m κ) (B : Branch G n e k) (X : TableAssignment G e k) :=
  (∀ i ∈ B.arcs, X.x i = B.fixed.x i) ∧
  (∀ j ∈ B.tables, X.q j = B.fixed.q j ∧ X.h j = B.fixed.h j) ∧
  ∀ S, Cell T B S →
    let A := inCell P B S X
    LocalChoice P B S A ∧
      ((¬∃ p ∈ B.pairs, CoversCell T p S) → A.x = 0 ∧ A.q = 0 ∧ A.h = 0)

/-- Claim 9.C (b). The entry of X at each remaining table costs at most τ. -/
def RemainingTableCosts (T : Survivor P m κ) (B : Branch G n e k) (X : TableAssignment G e k) :=
  ∀ j, j ∉ B.tables → X.c j ≤ τ m T.scale

/-- Claim 9.C (c). A covering pair with a long return excludes improvements on S(u,v). -/
def NoLocalImprovement (T : Survivor P m κ) (B : Branch G n e k) (X : TableAssignment G e k) :=
  ∀ S, Cell T B S → ∀ p ∈ B.pairs, CoversCell T p S →
    ¬NearBy T.D.D T.dist p.v p.u (5*δ) → ¬Improvement P X (largeIntersection T.D.D T.dist p)

/-- Claim 9.C (a)–(c). These properties concern X on a branch. Boundary.Describes
below gives the construction rules for every branch independently of X. -/
def Preserved (T : Survivor P m κ) (B : Branch G n e k) (X : TableAssignment G e k) :=
  PreservesAssignment T B X ∧ RemainingTableCosts T B X ∧ NoLocalImprovement T B X

/-- Section 9.2 after Claim 9.B. Bound on the total length of the cycles. -/
def Θ (m κ : ℕ) : ℚ := α m κ + m * Ξ₂ m κ + m^2

/-- Section 9.2. The marking budget R = 2m + ẑ/τ, cancelling ẑ using (9.2) and δ = 1/16. -/
def R (m κ : ℕ) := 2*m + α m κ * 16 * 2^(Z m+1)

/-- Equation (9.3). Marked entries, ball crossings and exceptional occurrences. -/
def boundaryBudget (m κ : ℕ) :=
  R m κ + 4*Ξ₃ (Θ m κ)*Ξ₄ m (Θ m κ) + Ξ₅ m (Θ m κ)

/-- Equation (9.3) in the proof of Claim 9.C. The two enumerated sets share one
budget. Subsequent forced zeros at the other positions are outside these sets. -/
def WithinBoundaryBudget (m κ : ℕ) (arcs : Finset (Fin e)) (tables : Finset (Fin k)) :=
  arcs.card + tables.card ≤ boundaryBudget m κ

/-- Section 9.4. After the boundary choices, retain precisely the internal arcs
with positive capacity and cost at most δa. The other counts are forced to zero. -/
def RetainArc (T : Survivor P m κ) (B : Branch G n e k) (i : Fin e) :=
  0 < P.hi i ∧ P.price.val i ≤ δ*T.scale ∧
    ∃ S, Cell T B S ∧ P.D.tail i ∈ S ∧ P.D.head i ∈ S

/-- Section 9.4. A remaining table belongs to the unique cell with at least two
terminals. LocalChoice fixes all coordinates outside that cell to zero. If there
is no such cell the entire entry is fixed to (0,0). -/
def AssignTable (T : Survivor P m κ) (B : Branch G n e k) (j : Fin k) :=
  if j ∈ B.tables then
    (¬∃ S, Cell T B S ∧ Majority P S j) ∧ B.fixed.q j = 0 ∧ B.fixed.h j = 0
  else
    ∃ S, Cell T B S ∧ B.owner j ∈ S ∧ Majority P S j

/-- Claim 9.C. Separate the positions enumerated in (9.3) from later forced zeros.
The branch records the combined masks. Only the guessed positions use the budget. -/
structure Boundary (e k : ℕ) where
  guessedArcs : Finset (Fin e)
  guessedTables : Finset (Fin k)
  zeroArcs : Finset (Fin e)
  zeroTables : Finset (Fin k)

/-- Claim 9.C. A fixed position is either guessed or forced to zero, never both.
Reserved tables are guessed even if the selected entry happens to be zero. -/
def Boundary.Describes (F : Boundary e k) (T : Survivor P m κ) (B : Branch G n e k) :=
  WithinBoundaryBudget m κ F.guessedArcs F.guessedTables ∧ T.reserved ⊆ F.guessedTables ∧
  Disjoint F.guessedArcs F.zeroArcs ∧ B.arcs = F.guessedArcs ∪ F.zeroArcs ∧
  Disjoint F.guessedTables F.zeroTables ∧ B.tables = F.guessedTables ∪ F.zeroTables ∧
  (∀ i, i ∉ F.guessedArcs → (i ∉ B.arcs ↔ RetainArc T B i) ∧ B.fixed.x i = 0) ∧
  ∀ j, j ∉ F.guessedTables → AssignTable T B j

/-- Claims 9.C and 9.D. Every branch uses at most Ξ₄ pairs from Lemma 9.5 and
therefore at most 2^(2Ξ₄) membership patterns. -/
def CellBranch (T : Survivor P m κ) (B : Branch G n e k) :=
  IndependentCells T B ∧ CandidateList T.D.D T.dist (Ξ₄ m (Θ m κ)) B.pairs ∧
  ∃ F : Boundary e k, F.Describes T B

/-- Claim 9.C (Partition subroutine). For a surviving estimate in the proof of Theorem 9.1
enumerate branches with independent local balances. Each branch obeys (9.3), uses at most
Ξ₄ pairs and meets the construction rules of Section 9.4 required by Claim 9.D.
If z ≤ ẑ ≤ 2z, one branch preserves X,
with zero counts and entries (0,0) in uncovered cells and remaining table costs at most τ.
For each covering pair with return distance above 5δ, X has no local improvement on S(u,v). -/
theorem partitionSubroutine :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ m κ : ℕ,
      let d := time (m,κ)
      let b := bits (m,κ)
      ∀ (G : Type) [AddCommGroup G] [Fintype G]
      (g : Fin (Fintype.card G) ≃ G) {n e k : ℕ} (P : TableGraph G n e k) (T : Survivor P m κ),
      Runs q d b P.dimensions (packingInput m κ (T.input g)) fun out ↦
        ∃ branches : List (Branch G n e k), out = .ofList (fun B ↦ B.input g) branches ∧
          (∀ B ∈ branches, CellBranch T B) ∧
          ∀ X, Chosen P X → P.cost X ≤ T.zHat.val 0 → T.zHat.val 0 ≤ 2*P.cost X →
            ∃ B ∈ branches, Preserved T B X := by
  sorry

/-! ### Calls in the cell subroutine

The first bit of a request chooses the solver. The first bit of either reply says
whether a feasible assignment follows. Both programs read the numbered instance
and balances. Neither receives the chosen optimum. -/

/-- Claim 9.D. The ordinary alternative uses Lemma 4.6 over the current group with
no extra intervals. Only the optimal assignment is needed after dropping the label. -/
def OrdinarySolver (q : ICode) (order d b : ℕ) :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H], Fintype.card H = order → ∃ coeff : ℕ,
    ∀ {n e k : ℕ} (h : Fin (Fintype.card H) ≃ H)
      (P : TableGraph H n e k) (balance : Vec ℤ n), P.Valid →
      Runs q d b P.dimensions (.pair (P.input h) (.integerVector balance))
        (OrdinaryFlowOptimum h P balance) coeff

/-- Claim 9.D. The induction hypothesis supplies this very program for Theorem 9.1
on all smaller groups. Take maxima of its two degrees over the smaller orders.
Each group retains its own coefficient. The caller reads none of these bounds. -/
def SmallerGroups (subgroup : ICode) (order d b : ℕ) :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H], Fintype.card H < order → ∃ coeff : ℕ,
    ∀ {n e k : ℕ} (h : Fin (Fintype.card H) ≃ H)
      (P : TableGraph H n e k) (balance : Vec ℤ n), P.Valid →
      Runs subgroup d b P.dimensions (.pair (P.input h) (.integerVector balance))
        (FlowOptimum h P balance) coeff

/-- Claim 9.D. A request specifies the type of optimization and a valid numbered
flow problem. A true tag asks for a prescribed label over L, a false tag for
ordinary optimization without a label constraint. Include even isolated vertices when
bounding the size of the requested instance by C times the parent size N. -/
def optimizationRequest {H : Type} [AddCommGroup H] [Fintype H]
    (h : Fin (Fintype.card H) ≃ H) (label : Bool) (C N : ℕ) (request args : Value) :=
  request = .pair (.bit label) args ∧
  ∃ (n e k : ℕ) (P : TableGraph H n e k) (b : Vec ℤ n), P.Valid ∧
    2 + P.dimensions ≤ C * N ∧ args = .pair (P.input h) (.integerVector b)

/-- Claim 9.D. Supply the surviving estimate, boundary choices, cell and numbering
of the subgroup L in the ambient group. -/
def cellInput (g : Fin (Fintype.card G) ≃ G) (T : Survivor P m κ)
    (B : Branch G n e k) (S : Finset (Fin n)) (h : Fin (Fintype.card T.L) ≃ T.L) :=
  Value.pair (T.input g) (.pair (B.input g)
    (.pair (.mask S) (.vec (Fintype.card T.L) fun i ↦ .groupIndex g (h i).val)))

/-- Claim 9.D. Either make at most one ordinary optimization request over the ambient
group G without a label constraint (false), or make at most |L| prescribed-label requests
to the supplied solver over the strictly smaller subgroup L (true). Zero calls are allowed.
Each request has size N′ ≤ C(m) N, including isolated vertices. CountedRuns charges the
caller, request and reply movement and the full execution of each solver. The coefficient
for this total cost may depend on G. The request-size factor C(m) is computable. -/
def CellOptimizations (q ordinary subgroup : ICode) (C d b coeff : ℕ)
    (g : Fin (Fintype.card G) ≃ G) (T : Survivor P m κ)
    (B : Branch G n e k) (S : Finset (Fin n)) (accept : Value → Prop) :=
  ∀ h : Fin (Fintype.card T.L) ≃ T.L,
    let input := packingInput m κ (cellInput g T B S h)
    let N := 2 + P.dimensions
    -- Each request has size at most C · N in either mode.
    (CountedRuns q (chargedCall ordinary (optimizationRequest g false C N))
      1 d b P.dimensions input accept coeff) ∨
    (CountedRuns q (chargedCall subgroup (optimizationRequest h true C N))
      (Fintype.card T.L) d b P.dimensions input accept coeff)

/-- Claim 9.D. Each local assignment carries its original label and cost. On every
preserved branch the list matches the local label of X at no higher cost. -/
def CellAnswer (g : Fin (Fintype.card G) ≃ G) (T : Survivor P m κ)
    (B : Branch G n e k) (S : Finset (Fin n)) (out : Value) :=
  ∃ xs : List (TableAssignment G e k), xs.length ≤ Fintype.card G ∧
    out = .ofList (fun A ↦ .pair (flowOutput g A)
      (.pair (.groupIndex g (totalLabel P A)) (.rat (P.cost A)))) xs ∧
    (∀ A ∈ xs, LocalChoice P B S A) ∧
    ∀ X, Chosen P X → Preserved T B X →
      ∃ A ∈ xs, totalLabel P A = totalLabel P (inCell P B S X) ∧
        P.cost A ≤ P.cost (inCell P B S X)

/-- Claim 9.D (Cell subroutine). Assume Theorem 9.1 for smaller groups and take a cell
of a branch constructed in Section 9.4. The standing hypothesis CellBranch includes the
construction rules as well as IndependentCells. Return at most |G| feasible local assignments
with labels and costs. Under Claim 9.C (a)–(c), one matches the local label of X at no
higher cost. Use at most one ordinary optimization or at most |L| optimizations over L.
Each request has size at most C(m) times the parent size. One caller works with
any supplied inductive solver. The two degrees are computable from m, κ and the solver's
time and width degrees. For each fixed G one coefficient bounds the complete runs. -/
theorem cellSubroutine :
    ∃ (q ordinary : ICode) (C : ℕ → ℕ) (time width : CellParameters → ℕ),
      Computable C ∧ Computable time ∧ Computable width ∧
    ∀ (a : CellParameters) (order : ℕ), order ≤ a.orderBound →
    ∀ subgroup : ICode, SmallerGroups subgroup order a.recursiveTimeDegree a.recursiveWidthDegree →
      OrdinarySolver ordinary order (time a) (width a) ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], Fintype.card G = order → ∃ coeff : ℕ,
        ∀ (g : Fin (Fintype.card G) ≃ G) {n e k : ℕ} (P : TableGraph G n e k)
          (T : Survivor P a.orderBound a.deletionBound) (B : Branch G n e k) S,
          CellBranch T B → Cell T B S →
          CellOptimizations q ordinary subgroup (C a.orderBound) (time a) (width a) coeff
            g T B S (CellAnswer g T B S) := by
  sorry

end GroupOptimization.GroupConstrainedIP
