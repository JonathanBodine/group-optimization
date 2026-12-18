module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.InequalityData
public import Challenges.GroupConstrainedIP.MatrixPromises

/-!
# Theorem 1.8. Integer programming over dilations
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace Dilation

open Polyhedra IP GroupSFM.Machine

/-- The trivial group removes the label constraint in Theorem 1.8. -/
abbrev zeroLabel (n : ℕ) : Vec Unit n := 0

/-- Theorem 1.8 supplies the integral matrix and right-hand side, rational cost and dilation t. -/
structure Data where
  p : ℕ
  n : ℕ
  A : Mat ℤ p n
  b : Vec ℤ p
  c : Fractions n
  t : ℤ

namespace Data

variable (I : Data)

/-- The inequalities of Theorem 1.8 use t times b. -/
def problem := Inequalities.plain I.A (I.t • I.b) I.c.val (zeroLabel I.n) ()

/-- Theorem 1.8 counts only rows and columns. -/
def size := I.p + I.n

/-- Theorem 1.8 supplies t separately in an integer register. -/
def input : Value :=
  .pair (.integerMatrix I.A) (.pair (.integerVector I.b) (.pair (.fractions I.c) (.rat I.t)))

end Data

end Dilation

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

/-- Theorem 1.8 (Integer programming over dilations).
Minimize a rational cost over integral x with Ax ≤ tb in deterministic strongly polynomial time
when rank-order minors have magnitude at most three and the input integer t is at least two. -/
theorem dilation :
  ∃ (p : ICode) (d e : ℕ), ∀ I : Dilation.Data, RankMinors I.A 3 → 2 ≤ I.t →
    Solves p d e I.size I.input I.problem.Correct := by
  sorry

end GroupConstrainedIP

end GroupOptimization
