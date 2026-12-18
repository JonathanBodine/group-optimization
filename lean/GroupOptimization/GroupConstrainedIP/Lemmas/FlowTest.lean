import GroupOptimization.GroupConstrainedIP.Lemmas.FlowDeletion
import Challenges.GroupConstrainedIP.Lemmas.Subruns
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

/-- Section 9.1 after Lemma 9.2. Cap each residual arc capacity at m − 1. -/
def cappedUpper (u : Vec ℤ e) (m : ℕ) : Vec ℤ e :=
  fun i ↦ min (u i) (↑(m-1) : ℤ)

/-- Section 9.1. Keep exactly the entries in the smaller trace box, at the original
costs. The order of the surviving entries in the table is immaterial. -/
def TraceRestriction (original restricted : Ports.Table G) (m : ℕ) :=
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

end GroupOptimization.GroupConstrainedIP
