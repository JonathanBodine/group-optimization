module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.InequalityData

/-!
# Corollary 5.4. Inequalities and coordinate bounds
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

/-- Corollary 5.4 (Inequalities and coordinate bounds).
The deterministic program of Theorem 1.1 extends by slack variables to integral TU
equations and inequalities with coordinate bounds. Both degrees are computable from |G|.
The coefficient may depend on the fixed group. -/
theorem inequalitiesAndCoordinateBounds :
    ∃ (q : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ, ∀ I : InequalityIP.Trial,
        (I.base.L.G ≃+ G) → TotallyUnimodular I.problem.A →
        Solves q (d I.base.L.m) (e I.base.L.m) I.size I.input I.problem.Correct C := by
  sorry

end GroupConstrainedIP

end GroupOptimization
