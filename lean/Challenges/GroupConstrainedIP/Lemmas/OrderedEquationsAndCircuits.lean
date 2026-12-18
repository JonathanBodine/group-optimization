import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.TrialData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open OrderedRow Circuits

variable {p n k : ℕ}

/-- Claim 10.A (Row normalization). In the proof of Theorem 10.1 assume rational consistency
and independent retained equations. Report integer inconsistency or give rows with integral
targets, entries of magnitude at most D and changes of magnitude at most D² on circuits
of the preceding kernel. Preserve the row space and solution set of every prefix.
Appendix G.1 clears a basis and scales a pivot to one before taking the least clearing
multiplier. The witnesses describe the computation without adding output fields. -/
theorem rowNormalization :
    ∀ k D : ℕ, ∃ (q : ICode) (d e : ℕ), ∀ (p n : ℕ) (T : Mat ℤ p n) (b : Vec ℤ p)
      (w : Fin k → OrderedRow n), Retained T w D → (∃ x, PrefixSolution T b w k x) →
      let input := Value.pair (.pair (.idx n) (.integerMatrix T))
        (.pair (.integerVector b) (.vec k fun i ↦ (w i).input))
      Runs q d e (p+n+k) input fun out ↦
        (out = noResult ∧ (∀ x, ¬PrefixSolution T b w k (intVec ℚ x)) ∧
          ∃ i y t, Trial.RowPivot T b w i y t ∧ ¬∃ row, Trial.Normalize y t D row) ∨
        ∃ v : Fin k → OrderedRow n, out = withResult (.vec k fun i ↦ (v i).input) ∧
          (∀ i, ∃ y t, Trial.RowPivot T b w i y t ∧ Trial.Normalize y t D (v i)) ∧
          Normalized T v D ∧
          ∀ j (hj : j ≤ k),
            -- Preserve the row space of this prefix.
            columns (H T w j hj)ᵀ = columns (H T v j hj)ᵀ ∧
            -- Preserve its entire solution set.
            (∀ x, PrefixSolution T b w j x ↔ PrefixSolution T b v j x) := by
  sorry

/-- Lemma 10.2 (Conformal length). For every nonnegative conformal circuit expansion
of a Graver vector in a normalized prefix, (G.1) bounds the sum of the coefficients.
It also bounds the change on the next row after multiplication by D². -/
theorem conformalLength :
    Computable (fun z : ℕ × ℕ ↦ Λ z.1 z.2) ∧
    ∀ (p n k D : ℕ) (T : Mat ℤ p n) (w : Fin k → OrderedRow n), Normalized T w D →
      (∀ j (hj : j ≤ k), LengthBound (H T w j hj) (Λ D j)) ∧
      ∀ i : Fin k, ∀ h, Graver (H T w i.val i.isLt.le) h →
        ((w i).w ⬝ᵥ h).natAbs ≤ D^2 * Λ D i.val := by
  sorry

/-- Section 10.2.1. X at stage i.val precedes paper step i.val + 1.
Use real coordinates for convex combinations. -/
def Levels (I : Center.Data) (w : Fin k → OrderedRow I.n) (M : Fin k → ℕ) (i : Fin k) :=
  {x : Vec ℝ I.n | ∃ z, x = intVec ℝ z ∧ I.problem.Feasible z ∧
    ∀ j, if j < i then (w j).w ⬝ᵥ z = (w j).num
         else (w j).w ⬝ᵥ z ≡ (w j).num [ZMOD (M j : ℤ)]}

/-- Lemma 10.3 (Interpolation). In a finite box a combination at an admissible level can be
formed entirely from points on that level. -/
theorem interpolation :
    ∀ (I : Center.Data) (D : ℕ) (w : Fin k → OrderedRow I.n) (M : Fin k → ℕ),
      (∀ a, (I.sys.lower a).isSome ∧ (I.sys.upper a).isSome) →
      Normalized I.sys.T w D → Moduli D I.L.m M →
      ∀ (i : Fin k) (t : ℤ), t ≡ (w i).num [ZMOD (M i : ℤ)] →
        let X := Levels I w M i
        let s := fun x ↦ intVec ℝ (w i).w ⬝ᵥ x
        ∀ x ∈ convexHull ℝ X, s x = t → x ∈ convexHull ℝ {z ∈ X | s z = t} := by
  sorry

end GroupOptimization.GroupConstrainedIP
