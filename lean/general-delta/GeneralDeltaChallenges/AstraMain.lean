module

public import Challenges.GroupConstrainedIP.MatrixPromises
public import Challenges.GroupConstrainedIP.Minimizer

/-! # Theorem 1.1. Δ-modular integer programming with prescribed group label -/

@[expose] public section

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine

/-- No rank promise is imposed. Each rational is presented by its numerator
and a positive denominator, and the finite abelian group is numbered. -/
structure Labelled where
  m : ℕ
  n : ℕ
  A : Mat ℤ m n
  b : Vec ℤ m
  c : Fractions n
  L : Labelling.{0} n

namespace Labelled

variable (I : Labelled)

/-- The initial index and rational register carry the constants one.
The fraction vectors record the column count even if there are no rows. -/
def input : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair I.L.input (.pair (.integerMatrix I.A)
    (.pair (.integerVector I.b) (.fractions I.c))))

def Promised (Δ g : ℕ) : Prop := RankMinors I.A Δ ∧ I.L.m ≤ g

def Feasible (x : Vec ℤ I.n) : Prop :=
  I.A *ᵥ x ≤ I.b ∧ evaluate I.L.γ x = I.L.r

/-- Maximization. For unboundedness the algorithm must produce both the point
and an integral improving direction whose label is zero. -/
def Correct : Answer I.n → Prop
  | .infeasible => ∀ x, ¬ I.Feasible x
  | .optimal x => I.Feasible x ∧
      ∀ y, I.Feasible y → evaluate I.c.val y ≤ evaluate I.c.val x
  | .unbounded x w => I.Feasible x ∧ I.A *ᵥ w ≤ 0 ∧
      0 < evaluate I.c.val w ∧ evaluate I.L.γ w = 0

end Labelled

/-- One deterministic integer-machine program, with polynomial time and
bit bounds, over all the promised inputs at the specified parameters. -/
def LabelledAt (Δ g : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : Labelled, I.Promised Δ g →
    Solves q d e (I.m + I.n) I.input I.Correct

/-- Theorem 1.1. Both positive bounds are fixed before choosing the program. -/
def LabelledIP : Prop := ∀ Δ g : ℕ, 1 ≤ Δ → 1 ≤ g → LabelledAt Δ g

end GroupOptimization.GeneralDeltaIP.Astra
