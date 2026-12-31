import GeneralDeltaChallenges.Rational

/-! # Integer minimization with rational bounds and costs

The rational-input extension in c9bda9ed600fb6d0, with the rank-order
minor promise and the oracle-free arithmetic machine of Paper II.
-/

namespace GroupOptimization.GeneralDeltaIP

open Polyhedra Matrix IP GroupSFM.Machine GroupConstrainedIP

namespace Fractional

/-- Each entry of `b` and `c` is given by an integer numerator and a positive
integer denominator. The arrays may be empty and fractions need not be reduced. -/
structure Instance where
  m : ℕ
  n : ℕ
  A : Mat ℤ m n
  b : Fractions m
  c : Fractions n

namespace Instance

variable (I : Instance)

def input : Value :=
  .pair (.integerMatrix I.A) (.pair (.fractions I.b) (.fractions I.c))

def Feasible (x : Vec ℤ I.n) : Prop :=
  ∀ i, ((I.A *ᵥ x) i : ℚ) ≤ I.b.val i

/-- Infeasibility, a minimizer, or a feasible point and a strictly
decreasing integral recession direction. -/
def Correct : Answer I.n → Prop :=
  Outcome I.Feasible (fun d ↦ I.A *ᵥ d ≤ 0) (evaluate I.c.val)

end Instance

end Fractional

/-- One program for all dimensions and all ranks at the specified bound. -/
def FractionalAt (Δ : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : Fractional.Instance, RankMinors I.A Δ →
    Solves q d e (I.m + I.n) I.input I.Correct

/-- At Δ = 0 the program for bound one suffices by promise inclusion. -/
def FractionalExtension : Prop :=
  ∀ Δ : ℕ, SolvableAt (max 1 Δ) → FractionalAt Δ

end GroupOptimization.GeneralDeltaIP
