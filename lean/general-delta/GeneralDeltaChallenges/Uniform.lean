import GeneralDeltaChallenges.Pricing

/-! # Equations of cap one with a bounded group order

The matrix need not be primitive. The group table is input, along with
arbitrary variable intervals and rational costs. Only the dimension sum
is charged to the running time.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open IP GroupConstrainedIP GroupSFM.Machine

def UniformEquations : Prop :=
  ∀ g : ℕ, ∃ (q : ICode) (d e : ℕ), ∀ J : Center.Data,
    LinearIndependent ℚ (overQ J.sys.T).row →
    Cap.AtMost (Cap.rowSpace J.sys.T) 1 → J.L.m ≤ g →
    Solves q d e J.size J.input J.problem.Correct

def UniformBinary : Prop := ∀ g a : ℕ, BinarySolverAt 1 g a

end GroupOptimization.GeneralDeltaIP.Pricing
