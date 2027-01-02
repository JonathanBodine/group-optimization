module

public import Challenges.DeltaModularIP.Optimization

/-!
# Theorem 1.2. Box problems at bounded maximal-minor ratio
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

/-- Theorem 1.2 (Box problems at bounded maximal-minor ratio), proved in Section 4.1.
For fixed bounds D on μ and g on the label group order, solve (1.3) deterministically
in strongly polynomial time, given integral equations or an integral basis.
The unbounded answer includes a feasible point and an improving direction. -/
theorem boxProblemsAtBoundedRatio (D g : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g) :
    ∃ (q : Program) (d e : ℕ), ∀ {n p : ℕ} (L : RationalSpace (Fin n))
      (A : Presentation n p) (B : Box n), A.Describes L → μ L ≤ D → B.labels.m ≤ g →
      StrongRun q d e (n + p) (B.problemInput A) (Returns (B.Correct L)) := by
  sorry

end GroupOptimization.DeltaModularIP
