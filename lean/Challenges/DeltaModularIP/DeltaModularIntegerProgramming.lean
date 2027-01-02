module

public import Challenges.DeltaModularIP.Optimization

/-!
# Theorem 1.1. Δ-modular integer programming
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

/-- Theorem 1.1. For fixed positive Δ and g, one deterministic strongly polynomial
program maximizes a rational objective under integral inequalities and a label
constraint. It reports infeasibility, an optimum, or a point and an improving ray. -/
theorem deltaModularIntegerProgramming (Δ g : ℕ) (hΔ : 1 ≤ Δ) (hg : 1 ≤ g) :
    ∃ (q : Program) (d e : ℕ), ∀ I : IPData, DeltaModular I.A Δ → I.L.m ≤ g →
      StrongRun q d e (I.p + I.n) I.input (Returns (IPCorrect I)) := by
  sorry

end GroupOptimization.DeltaModularIP
