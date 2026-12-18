module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer
public import Challenges.GroupConstrainedIP.TableProblems

@[expose] public section

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open ResiduePatterns Ports

variable {G : Type} [AddCommGroup G] {n e k : ℕ}

/-- Definition 3.1. A single homogeneous TU system realizes the entire table. Its kernel
enforces the zero trace sum even without the finite box. -/
def TURealizable (C : Table G) :=
  ∃ (s p : ℕ) (M : Matrix (Fin p) (Fin s ⊕ Fin 3) ℤ) (l u : Fin s ⊕ Fin 3 → ℤ)
    (c : Vec ℚ s) (γ : Vec G s), TotallyUnimodular M ∧
    (∀ z q, M *ᵥ Sum.elim z q = 0 → q ∈ W) ∧
    ∀ q ∈ W, ∀ h,
      let F := fun z ↦ M *ᵥ Sum.elim z q = 0 ∧ l ≤ Sum.elim z q ∧ Sum.elim z q ≤ u ∧
        evaluate γ z = h
      ∀ a, C.offers q h a ↔ (∃ z, F z ∧ evaluate c z = a) ∧ ∀ z, F z → a ≤ evaluate c z

/-- Section 3.1. f(q) takes its minimum over the finite entries at trace q.
It is used only on the domain. Zero fills the unused positions outside the domain. -/
def traceCost (C : Table G) (q : Triple) : ℚ :=
  ((Finset.univ.filter fun i ↦ (C.row i).q = q).image fun i ↦ (C.row i).c).min.untopD 0

/-- Definition 4.1. Witness for the existential in Table.Splitting (Tables.lean).
Here a and b package the two finite entries and D is specified, so that Definition 4.3
and Lemma 9.2 can refer to its individual increments. -/
def Split (C : Table G) (a b : Entry G) (D : Changes G) :=
  C.offers a.q a.h a.c ∧ C.offers b.q b.h b.c ∧
  C.SplittingList a b D

/-- Section 3.2. A balance vector selects flows, an anchor selects potentials. -/
abbrev Problem (n : ℕ) := Vec ℤ n ⊕ Fin n

/-- Section 3.2. Only the potential problem requires connectivity. -/
def GraphProblem (P : TableGraph G n e k) (mode : Problem n) :=
  P.Valid ∧ match mode with
    | .inl _ => True
    | .inr _ => P.D.Connected

/-- Equation (3.2). Potential differences at the ordered terminals, cyclically. -/
def Q (P : TableGraph G n e k) (φ : Vec ℤ n) (j : Fin k) : Triple :=
  fun i ↦ φ (P.terminals j (i-1)) - φ (P.terminals j i)

/-- Theorem 9.1 and Lemma 4.6. Ordinary outflows and all table contributions
give the prescribed balance vector. -/
def FlowBalance (P : TableGraph G n e k) (b : Vec ℤ n) (x : Vec ℤ e) (q : Fin k → Triple) :=
  P.D.outflow x + ∑ j, contribution (P.terminals j) (q j) = b

/-- Theorem 6.1 and Lemma 4.6. Potential and terminal differences with anchor a. -/
def PotentialEquations (P : TableGraph G n e k) (a : Fin n) (φ : Vec ℤ n)
    (x : Vec ℤ e) (q : Fin k → Triple) :=
  φ a = 0 ∧ x = (fun i ↦ φ (P.D.head i) - φ (P.D.tail i)) ∧ q = Q P φ

/-- Section 3.2. Equations on the two types of assignments. Flows have no potential component,
so set it to zero. -/
def Linked (P : TableGraph G n e k) (φ : Vec ℤ n) (x : Vec ℤ e) (q : Fin k → Triple) :
    Problem n → Prop
  | .inl b => φ = 0 ∧ FlowBalance P b x q
  | .inr a => PotentialEquations P a φ x q

/-- Section 3.2 without the total label equation. -/
def Ordinary (P : TableGraph G n e k) (mode : Problem n) (φ : Vec ℤ n)
    (X : TableAssignment G e k) :=
  Linked P φ X.x X.q mode ∧ P.Choices X

/-- Equation (3.1). The total label of an assignment. -/
def totalLabel (P : TableGraph G n e k) (X : TableAssignment G e k) :=
  evaluate P.D.gain X.x + ∑ j, X.h j

/-- Equation (3.1). Add the prescribed label to the ordinary constraints. -/
def Labelled (P : TableGraph G n e k) (mode : Problem n) (φ : Vec ℤ n)
    (X : TableAssignment G e k) :=
  Ordinary P mode φ X ∧ totalLabel P X = P.target

/-- Section 9.1. A residual flow instance has zero balances. -/
def ResidualFlow (P : TableGraph G n e k) (X : TableAssignment G e k) :=
  Ordinary P (.inl 0) 0 X

/-- A table assignment encoded by its flows, traces and labels as in Theorem 9.1. -/
def flowOutput {m : ℕ} (g : Fin m ≃ G) (X : TableAssignment G e k) :=
  tableOutput g X.x X

/-- Theorem 9.1 and Claims 9.A and 9.D. Minimize over the given feasible flows.
Read the success bit before the assignment. A false bit means no such flow exists. -/
def MinimumFlow {m : ℕ} (g : Fin m ≃ G) (P : TableGraph G n e k)
    (F : TableAssignment G e k → Prop) (out : Value) :=
  (out = noResult ∧ ∀ X, ¬F X) ∨
    ∃ X, out = withResult (flowOutput g X) ∧ F X ∧ ∀ Y, F Y → P.cost X ≤ P.cost Y

/-- Theorem 9.1. A cheapest flow of balance b and prescribed total label, or infeasibility. -/
def FlowOptimum {m : ℕ} (g : Fin m ≃ G) (P : TableGraph G n e k) (b : Vec ℤ n) :=
  MinimumFlow g P (Labelled P (.inl b) 0)

/-- Claim 9.D. The ordinary alternative drops just the total label equation. -/
def OrdinaryFlowOptimum {m : ℕ} (g : Fin m ≃ G) (P : TableGraph G n e k) (b : Vec ℤ n) :=
  MinimumFlow g P (Ordinary P (.inl b) 0)

end GroupOptimization.GroupConstrainedIP
