import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Relaxation
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.LinearData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

/-- Lemma 2.1 (Linear programming). Determine LP status.
Return a Farkas multiplier, a point and improving direction, or primal and dual optima,
choosing an optimal vertex whenever one exists. The operation count is polynomial in the
dimensions and supplied matrix-entry bit bound B. Register sizes, including those of the
output fractions, are polynomial in the full input size. -/
theorem linearProgramming :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n B : ℕ) (A : Mat ℤ p n) (b : Fractions p) (c : Fractions n),
      (∀ i j, (A i j).natAbs.size ≤ B) →
      Runs q d e (p+n+B) (lpInput A b c B) (LPReply A b.val c.val) := by
  sorry

/-- Lemma 2.2 (Conformal decomposition). Every vector in a rational subspace U is a
conformal sum of at most dim U circuits with positive weights. In a TU kernel circuit
entries are zero or ±1 and integral vectors admit integral weights. -/
theorem conformalDecomposition :
    ∀ (n : ℕ) (U : Submodule ℝ (Vec ℝ n)), RationalSpace U →
    (∀ x ∈ U, ∃ k ≤ Module.finrank ℝ U, ∃ (f : Fin k → Vec ℤ n) (a : Vec ℝ k),
      Expansion U x f a ∧ ∀ i, 0 < a i) ∧
    ∀ (p : ℕ) (T : Mat ℤ p n), TotallyUnimodular T → U = kernel T →
      (∀ f, Circuit U f → ∀ j, |f j| ≤ 1) ∧
      ∀ z : Vec ℤ n, intVec ℝ z ∈ U → ∃ k ≤ Module.finrank ℝ U,
        ∃ (f : Fin k → Vec ℤ n) (a : Vec ℕ k),
          Expansion U (intVec ℝ z) f (fun i ↦ a i) ∧ ∀ i, 0 < a i := by
  sorry

/-- Lemma 2.3 (Proximity in a TU system). If the prescribed label is attainable, some
labelled optimum differs from the given ordinary optimum by at most m − 1 conformal
circuits, counting repetitions. -/
theorem proximityInTUSystem :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (p n : ℕ) (P : Instance p n G) (x₀ : Vec ℤ n),
      TotallyUnimodular P.T → P.Contains x₀ →
      (∀ y, P.Contains y → evaluate P.c x₀ ≤ evaluate P.c y) → (∃ y, P.Feasible y) →
      ∃ x, P.Correct (.optimal x) ∧ (∀ i, (x i - x₀ i).natAbs ≤ Fintype.card G - 1) ∧
        ∃ k ≤ Fintype.card G - 1, ∃ f : Fin k → Vec ℤ n,
          (∑ i, f i) = x - x₀ ∧ ∀ i, Circuit (kernel P.T) (f i) ∧ ConformalTo (f i) (x - x₀) := by
  sorry

end GroupOptimization.GroupConstrainedIP
