import GeneralDeltaChallenges.Main
import GeneralDeltaChallenges.Cap
import Challenges.GroupConstrainedIP.Relaxation

/-! # Problem 1.4 and the optimization assertion of Theorem 1.5 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM.Machine GroupConstrainedIP

/-- The columns of A are the rows of the supplied integral row basis.
The group numbering is arbitrary, as in the integer machine of Paper II. -/
structure Box where
  N : ℕ
  r : ℕ
  A : Mat ℤ N r
  a : Fractions N
  lower : Vec (Option ℤ) N
  upper : Vec (Option ℤ) N
  c : Vec ℤ N
  L : GroupSFM.Labelling.{0} N

namespace Box

variable (I : Box)

def space := Cap.rowSpace I.Aᵀ

def Promised (D g : ℕ) : Prop :=
  LinearIndependent ℚ (overQ I.A).col ∧ Cap.AtMost I.space D ∧ I.L.m ≤ g

def input : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair I.L.input (.pair (.integerMatrix I.A)
    (.pair (.fractions I.a) (.pair (.ends I.lower) (.pair (.ends I.upper) (.integerVector I.c))))))

def Feasible (y : Vec ℤ I.N) : Prop :=
  intVec ℚ y - I.a.val ∈ I.space ∧ Within I.lower I.upper y ∧ evaluate I.L.γ y = I.L.r

def Direction (d : Vec ℤ I.N) : Prop :=
  intVec ℚ d ∈ I.space ∧ Recedes I.lower I.upper d ∧ evaluate I.L.γ d = 0

def Correct : Answer I.N → Prop
  | .infeasible => ∀ y, ¬ I.Feasible y
  | .optimal y => I.Feasible y ∧ ∀ z, I.Feasible z → I.c ⬝ᵥ z ≤ I.c ⬝ᵥ y
  | .unbounded y d => I.Feasible y ∧ I.Direction d ∧ d ≠ 0 ∧ 0 < I.c ⬝ᵥ d

end Box

/-- Time is bounded solely in terms of the ambient dimension at fixed D and g. -/
def BoxSolverAt (D g : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : Box, I.Promised D g →
    Solves q d e I.N I.input I.Correct

def BoxSolver : Prop := ∀ D g : ℕ, 1 ≤ D → 1 ≤ g → BoxSolverAt D g

end GroupOptimization.GeneralDeltaIP.Paper.S1
