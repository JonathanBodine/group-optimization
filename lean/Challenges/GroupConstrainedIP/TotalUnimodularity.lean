module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Minimizer

/-!
# Theorem 1.1. TU optimization with a label constraint
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

/-- Theorem 1.1 (TU optimization with a label constraint).
One deterministic program reads the group table and solves (1.1) in strongly polynomial
time for fixed G. The time and register-size degrees are computable functions of |G|.
Report infeasibility, return a minimizer, or give a feasible x and an integral d of negative
cost and zero label with x + td feasible for every integer t ≥ 0. -/
theorem tuOptimization :
    ∃ (p : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ, ∀ I : Center.Data,
        (I.L.G ≃+ G) → TotallyUnimodular I.sys.T →
        -- The numbering in I.L supplies the addition table. The isomorphism is only a hypothesis.
        Solves p (d I.L.m) (e I.L.m) I.size I.input I.problem.Correct C := by
  sorry

end GroupConstrainedIP

end GroupOptimization
