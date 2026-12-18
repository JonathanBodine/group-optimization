import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.RowData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

/-- Claim 13.A (Recognition). For fixed h and k, enumerate the pairs obtained by closing
independent columns and then independent restricted rows. Also list those passing the TU
test of Proposition 15.2, step (a). Neither enumeration needs a bound on the minors.
Under the promises of Theorem 13.1 find a pair satisfying (13.1) in strongly polynomial
time. The two masks indicate the deleted columns J and rows R. -/
theorem recognition :
    (∀ h k : ℕ, ∃ (enumerate : ICode) (d e : ℕ), ∀ (p n : ℕ) (A : Mat ℤ p n),
      Runs enumerate d e (p+n) (.pair (.idx n) (.integerMatrix A)) (DeletionLists A h k)) ∧
    (∀ Δ h k : ℕ, 1 ≤ Δ → ∃ (q : ICode) (d e : ℕ), ∀ (p n : ℕ) (A : Mat ℤ p n),
      AllMinors A Δ → (∃ J R, RegularDeletionWitness A h k J R) →
      Runs q d e (p+n) (.pair (.idx n) (.integerMatrix A)) fun out ↦
        ∃ (J : Finset (Fin n)) (R : Finset (Fin p)), out = .pair (.mask J) (.mask R) ∧
          RegularDeletionWitness A h k J R) := by
  sorry

end GroupOptimization.GroupConstrainedIP
