module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.NetworkData
public import Challenges.GroupConstrainedIP.Tables

/-!
# Section 3. The two optimization problems with explicit tables
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM.Machine ResiduePatterns Ports

/-- Data for the potential and flow problems of Theorems 6.1 and 9.1, equations (3.1)–(3.2).
Each table cost is displayed as a fraction in the same position as its finite entry. -/
structure TableGraph (G : Type) (n e k : ℕ) extends NetworkOpt.PricedGraph G n e where
  lo : Fin e → ℤ
  hi : Fin e → ℤ
  terminals : Fin k → Fin 3 → Fin n
  table : Fin k → Table G
  prices : ∀ j, IP.Fractions (table j).size
  displayed : ∀ j i, (prices j).val i = ((table j).row i).c
  target : G

/-- The choices in (3.1). The finite costs c are determined by the traces and
labels. They are used only when comparing assignments. -/
structure TableAssignment (G : Type) (e k : ℕ) where
  x : Fin e → ℤ
  q : Fin k → Triple
  h : Fin k → G
  c : Fin k → ℚ

/-- Sections 3.2 and 5.4. The finite pairs and displayed fractions are the second component
of TableGraph.tableInput. Claim 5.B needs just this part since the tree gives the terminals. -/
def menu {G : Type} {m : ℕ} (g : Fin m ≃ G) (C : Table G) (a : IP.Fractions C.size) :=
  Value.pair (.vec C.size fun i ↦ .pair (.integerVector (C.row i).q) (.groupIndex g (C.row i).h))
    (.fractions a)

namespace TableGraph

variable {G : Type} [AddCommGroup G] {n e k m : ℕ} (P : TableGraph G n e k)

/-- Theorems 6.1 and 9.1 count each trace in Ω once per table. Runs adds the leading 2. -/
def dimensions := n + e + ∑ j, (P.table j).domain.card

/-- The objective in (3.1) combines the arc and table costs. -/
def cost (A : TableAssignment G e k) := IP.evaluate P.price.val A.x + ∑ j, A.c j

/-- Equation (3.1) without the label equation. Both problems impose these bounds
and choose one finite entry per table. -/
def Choices (A : TableAssignment G e k) : Prop :=
  P.lo ≤ A.x ∧ A.x ≤ P.hi ∧ ∀ j, (P.table j).offers (A.q j) (A.h j) (A.c j)

/-- Theorems 6.1 and 9.1 assume loopless arcs and the splitting promise of Definition 4.1. -/
def Valid : Prop := P.D.Loopless ∧ ∀ j, (P.table j).Splitting

/-- The three terminal indices, finite pairs and displayed costs of table j in (3.1). -/
def tableInput (g : Fin m ≃ G) (j : Fin k) : Value :=
  .pair (.vec 3 fun i ↦ .idx (P.terminals j i).val)
    (menu g (P.table j) (P.prices j))

/-- Theorems 6.1 and 9.1 receive group data, arcs, bounds, costs and explicit tables.
The anchor or balance vector is separate. No realization or splitting list is provided. -/
def input (g : Fin m ≃ G) : Value :=
  let labels := Value.pair (.fixedTable g) (.pair (.labels g P.D.gain) (.groupIndex g P.target))
  let arcs := Value.vec e fun i ↦ .endpoints (P.D.tail i, P.D.head i)
  let bounds := Value.pair (.integerVector P.lo) (.integerVector P.hi)
  .pair (.idx n) (.pair labels (.pair (.pair arcs (.pair bounds (.fractions P.price)))
    (.vec k (P.tableInput g))))

end TableGraph

/-- In Theorem 6.1, z lists potentials in vertex order with the zero anchor omitted.
In Theorem 9.1 it lists the flow on every arc. The chosen traces and labels follow in
table order. This payload follows the success bit in a feasible reply. -/
def tableOutput {G : Type} {m r e k : ℕ} (g : Fin m ≃ G) (z : Fin r → ℤ)
    (A : TableAssignment G e k) : Value :=
  .pair (.integerVector z) (.pair (.vec k fun j ↦ .integerVector (A.q j)) (.labels g A.h))

end GroupConstrainedIP

end GroupOptimization
