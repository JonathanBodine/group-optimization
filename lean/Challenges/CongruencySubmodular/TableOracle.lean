module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.TableData

/-!
# Explicit tables and the minimization oracle (Theorem 6.2 and Proposition C.3)
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular.Tables

open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] [Fintype G] {n k d : ℕ}
variable (e : Fin (Fintype.card G) ≃ G)

/-- Section 6. One option consists of a group index and a rational register. -/
def optionInput (a : G × ℚ) : Value := .pair (.groupIndex e a.1) (.rat a.2)

/-- Theorem 6.2. A row gives the pattern, default label, and remaining options.
The zero penalty of the default is implicit. -/
def rowInput (row : Row G ℚ d) : Value :=
  .pair (.vec d fun i ↦ .idx (row.lengths i))
    (.pair (.groupIndex e row.defaultLabel) (.ofList (optionInput e) row.others))

/-- Theorem 6.2. Each chain is stored in order as a list of vertex indices. -/
def tableInput (T : Table (Fin n) G ℚ d) : Value :=
  let chains := Value.vec d fun i ↦ .ofList (fun v ↦ .idx v.val) (T.chains i)
  .pair chains (.ofList (rowInput e) T.rows)

/-- Theorem 6.2. The program sees the fixed addition table, labels, offset, target,
chains and tables. L and f are accessible only through minimization over the sets L[P,Q]. -/
def input (labels : Fin n → G) (offset r : G) (T : Fin k → Table (Fin n) G ℚ d) : Value :=
  .pair (.pair (.fixedTable e) (.labels e labels))
    (.pair (.pair (.groupIndex e offset) (.groupIndex e r)) (.vec k fun j ↦ tableInput e (T j)))

/-- Theorem 6.2. Count vertices, tables, chain entries, and options including each
default. The number of coordinates per pattern is bounded by the fixed d. -/
def size (T : Fin k → Table (Fin n) G ℚ d) : ℕ :=
  n + k + ∑ j, ((∑ i, ((T j).chains i).length) +
    ((T j).rows.map fun row ↦ 1 + row.others.length).sum)

/-- Theorem 6.2. A false bit reports infeasibility. Otherwise the selected set and
one option per table jointly minimize (6.3). -/
def Result (L : Finset (Finset (Fin n))) (labels : Fin n → G) (offset r : G)
    (T : Fin k → Table (Fin n) G ℚ d) (f : Finset (Fin n) → ℚ) (y : Value) : Prop :=
  (y = .bit false ∧ ∀ X w, ¬ Feasible L labels offset r T X w) ∨
  ∃ X w, Minimum L labels offset r T f X w ∧
    y = .pair (.mask X) (.vec k fun j ↦ optionInput e (w j))

/-- Theorem 6.2 and Proposition C.3. At depth h the algorithm may make at most
(n+1)^(2h+1) requests. Each reply can be any minimizer with its value, or the
empty reply when appropriate. Both bounds use the same complete computation. -/
def Solves (h : ℕ) (p : Code) (c b : ℕ)
    (L : Finset (Finset (Fin n))) (labels : Fin n → G) (offset r : G)
    (T : Fin k → Table (Fin n) G ℚ d) (f : Finset (Fin n) → ℚ) : Prop :=
  let x := input e labels offset r T
  let s := 2 + size T
  WithRequests (oracleCall L f h) p x fun t y ↦
    Result e L labels offset r T f y ∧ t.calls ≤ (n + 1) ^ (2 * h + 1) ∧
    -- Input penalties and the values actually returned by the oracle set the width allowance.
    t.time ≤ s ^ c ∧ t.bits ≤ (s + max x.width t.seen) ^ b

end GroupOptimization.CongruencySubmodular.Tables
