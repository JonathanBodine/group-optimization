module

public import Challenges.DeltaModularIP.Systems
public import Challenges.DeltaModularIP.Optimization

/-!
# Theorem C. Box optimization on TU blocks coupled through a signed graph
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module

/-- Theorem C (Box optimization on TU blocks coupled through a signed graph). In the row space or
kernel R of a given independent system with bounded unbalanced cycle packing, take a subspace Z of
bounded codimension given by an integral basis. At bounded μ for Z and bounded group order, solve
the labelled box problem on every translate of Z in deterministic strongly polynomial time.
Two-cycles count and there is no terminal arity bound. The nested pairs encode (system,
(useKernel, (basis Φ, (endpoint mask, box data)))). The bit useKernel selects the kernel when true
and the row space when false. For each coordinate the mask tells the program which lower and upper
endpoints are finite before it reads their values. An infinite endpoint carries no register. -/
theorem boxOptimizationOnTUBlocks (D g h q : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g) :
    ∃ (program : Program) (d e : ℕ), ∀ {n s : ℕ} (S : TUBlocks n) (useKernel : Bool)
      (Z : RationalSpace (Fin n)) (Φ : Matrix (Fin n) (Fin s) ℤ) (B : Box n),
      S.System → S.Independent → S.linkGraph.PackingAtMost q →
      let R := S.space useKernel
      IntegralBasis Φ Z → Z ≤ R → finrank ℚ R - finrank ℚ Z ≤ h →
      μ Z ≤ D → B.labels.m ≤ g →
      StrongRun program d e (n + S.m + S.v + S.t + s)
        (.pair S.input (.pair (.bit useKernel)
          (.pair (.integerMatrix Φ) (.pair B.boundMask B.input))))
        (Returns (B.Correct Z)) := by
  sorry

end GroupOptimization.DeltaModularIP
