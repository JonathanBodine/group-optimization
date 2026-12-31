module

public import Challenges.GroupConstrainedIP.MatrixPromises
public import Challenges.GroupConstrainedIP.Minimizer

/-!
# Strongly polynomial integer programming for every fixed determinant bound

Target `delta-modular-ip`, research record `a590f58fcafc01a3`.
This file depends only on Paper II's data and integer machine. The structural
route, its constants and all of its intermediate representations are private
to the proof.
-/

@[expose] public section

namespace GroupOptimization.GeneralDeltaIP

open Polyhedra IP Matrix GroupSFM.Machine GroupConstrainedIP

/-- All dimensions are allowed, including zero. -/
structure Instance where
  m : ℕ
  n : ℕ
  A : Mat ℤ m n
  b : Vec ℤ m
  c : Vec ℤ n

namespace Instance

variable (I : Instance)

/-- The length of the integer objective records the column count even with no rows. -/
def input : Value :=
  .pair (.integerMatrix I.A) (.pair (.integerVector I.b) (.integerVector I.c))

/-- Full column rank over the rationals and a bound on all full column minors.
Repeated rows give determinant zero, and the empty determinant is one. -/
def Promised (Δ : ℕ) : Prop :=
  (overQ I.A).rank = I.n ∧
    ∀ rows : Fin I.n → Fin I.m, (I.A.submatrix rows id).det.natAbs ≤ Δ

/-- Maximization over integer points. An unbounded answer must supply both an
integer starting point and an improving integer ray. An infeasibility answer
asserts that no integer point is feasible. Its run can be replayed. -/
def Correct : Answer I.n → Prop
  | .infeasible => ∀ x : Vec ℤ I.n, ¬ I.A *ᵥ x ≤ I.b
  | .optimal x => I.A *ᵥ x ≤ I.b ∧
      ∀ y : Vec ℤ I.n, I.A *ᵥ y ≤ I.b → I.c ⬝ᵥ y ≤ I.c ⬝ᵥ x
  | .unbounded x d => I.A *ᵥ x ≤ I.b ∧ I.A *ᵥ d ≤ 0 ∧ 0 < I.c ⬝ᵥ d

end Instance

/-- The same oracle-free deterministic program works for every promised input.
The degrees as well as the program may depend on the fixed bound. -/
def SolvableAt (Δ : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, I.Promised Δ →
    Solves q d e (I.m + I.n) I.input I.Correct

/-- The main challenge. No algorithm computing a program from Δ is required. -/
def GeneralDelta : Prop := ∀ Δ : ℕ, 1 ≤ Δ → SolvableAt Δ

end GroupOptimization.GeneralDeltaIP
