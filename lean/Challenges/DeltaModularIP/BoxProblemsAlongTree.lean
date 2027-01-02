module

public import Challenges.DeltaModularIP.Tree

/-!
# Theorem 1.3. Spaces along a tree
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

/-- Theorem 1.3 (Spaces along a tree), proved in Section 4.2. Under the leaf
bounds and the standing group bound |G| ≤ g of Section 2, solve (1.3) with a
number of operations polynomial in N, W, B, the vertex count and presentation
size. Register lengths are polynomial in the input dimensions and the largest
input register width. Only the operation bound uses the values of W and B.
Neither B nor a minimizing root is given. Only infinite bounds require a
supplied circuit bound. B satisfies the stated estimate if each edge has order
at most k and one shore with small integral equations. -/
theorem boxProblemsAlongTree (D g k : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g) :
    ∃ (q : Program) (d e : ℕ), ∀ {n v p : ℕ} (L : RationalSpace (Fin n))
      (A : Presentation n p) (box : Box n) (T : SpaceTree n v) (cInf : ℕ),
      A.Describes L → box.labels.m ≤ g → T.LeafBounds L D k → box.CircuitBound L cInf →
      let W := box.width g cInf
      let B := T.B L box.y₀.val W
      let input : GroupSFM.Machine.Value := .pair box.boundMask (T.problemInput A box cInf)
      OperationRun q d e (n + W + B + v + p) (n + v + p) input (Returns (box.Correct L)) ∧
        ∀ cEq : ℝ, 0 ≤ cEq → T.EquationCriterion L k cEq →
          (B : ℝ) ≤ (1 + n * cEq * W)^k := by
  sorry

end GroupOptimization.DeltaModularIP
