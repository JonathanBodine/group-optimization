module

public import Challenges.GroupConstrainedIP.MatrixPromises
public import Challenges.GroupConstrainedIP.Minimizer

/-!
# Theorem 1.1 (thm:main) · Trimodular integer programming

The input contains only the three arrays of the optimization problem.
Paper II supplies the determinant promise, machine, rational input format
and answer encoding. No solver, rank, basis or structural bound is input.
-/

@[expose] public section

namespace GroupOptimization.TrimodularIP

open Polyhedra IP Matrix GroupSFM.Machine GroupConstrainedIP

/-- Integral inequalities and a rational objective, including empty arrays. -/
structure Instance where
  m : ℕ
  n : ℕ
  A : Mat ℤ m n
  b : Vec ℤ m
  c : Fractions n

namespace Instance

variable (I : Instance)

/-- The length of the numerator array determines n even when m = 0. -/
def input : Value :=
  .pair (.integerMatrix I.A) (.pair (.integerVector I.b) (.fractions I.c))

/-- The three alternatives of Theorem 1.1, in the paper's maximization convention. -/
def Correct : Answer I.n → Prop
  | .infeasible => ∀ x : Vec ℤ I.n, ¬ I.A *ᵥ x ≤ I.b
  | .optimal x => I.A *ᵥ x ≤ I.b ∧
      ∀ y : Vec ℤ I.n, I.A *ᵥ y ≤ I.b → evaluate I.c.val y ≤ evaluate I.c.val x
  | .unbounded x d => I.A *ᵥ x ≤ I.b ∧ I.A *ᵥ d ≤ 0 ∧ 0 < evaluate I.c.val d

end Instance

/-- A single deterministic program and two fixed polynomial degrees. The promise
is on all minors of order rank over ℚ. Solves requires zero oracle calls. -/
def Trimodular : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, RankMinors I.A 3 →
    Solves q d e (I.m + I.n) I.input I.Correct

end GroupOptimization.TrimodularIP
