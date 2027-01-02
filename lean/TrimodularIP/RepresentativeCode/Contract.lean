import TrimodularIP.Representatives.FromSplit
import TrimodularIP.Toolkit.StepCode

/-! # Uniform program interface for Theorem 1.2 on TU column spaces -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open GroupConstrainedIP.Certificates

def TimedRepresentative : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {m n p : Ω → ℕ}
    {A : ∀ u, Mat ℤ (m u) (n u)} {h : ∀ u, Vec ℤ (m u)}
    {x c : ∀ u, Fractions (m u)},
    SP E (fun u ↦ .integerMatrix (A u)) → SP E (fun u ↦ .idx (n u)) →
    SP E (fun u ↦ .idx (p u)) → SP E (fun u ↦ .integerVector (h u)) →
    SP E (fun u ↦ .fractions (x u)) → SP E (fun u ↦ .fractions (c u)) →
    (∀ u, (A u).IsTotallyUnimodular) → (∀ u, p u = 2 ∨ p u = 3) →
    (∀ u q, Circuits.Circuit (columns (A u)) q → |h u ⬝ᵥ q| ≤ 3) →
    (∀ u, (fun i ↦ ((x u).val i : ℝ)) ∈ columns (A u)) →
    (∀ u, 0 ≤ (x u).val) → (∀ u, 0 ≤ (c u).val) →
    (∀ u, Covers (columns (A u)) (p u) (h u) (fun i ↦ ((c u).val i : ℝ)) 1) →
    ∃ g : ∀ u, Vec ℤ (m u), SP E (fun u ↦ .integerVector (g u)) ∧
      ∀ u, (∀ v, realVec v ∈ columns (A u) → g u ⬝ᵥ v ≡ h u ⬝ᵥ v [ZMOD p u]) ∧
        cost (realVec (g u)) (fun i ↦ ((x u).val i : ℝ)) ≤
          1170 * ((fun i ↦ ((c u).val i : ℝ)) ⬝ᵥ (fun i ↦ ((x u).val i : ℝ)))

end GroupOptimization.TrimodularIP.RepresentativeCode
