import GroupOptimization.Affine.Endpoints
import Challenges.GroupConstrainedIP.MinorSets

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix

/-- Claims I.A and I.B. The entries of a ternary row or vector lie in {−1, 0, 1}. -/
def Ternary {ι : Type} (v : ι → ℤ) := ∀ i, |v i| ≤ 1

variable {p n : ℕ}

/-- Claim I.A (Recovering the two TU matrices). In the numerical case of Theorem 15.5,
assume a ≥ 3, the minor promise and the entrywise ternary decomposition. Both matrices
are TU and their difference has rank at most one. The smallest-violation argument
used again in Claim I.B applies to any ternary matrix, independently of a and A. -/
theorem recoveringTwoTUMatrices :
    (∀ (a : ℤ) (A T T' : Mat ℤ p n), 3 ≤ a →
      (∀ (k : ℕ) (I : Fin k → Fin p) (J : Fin k → Fin n), InMinorSet a (A.submatrix I J).det) →
      (∀ i, Ternary (T i) ∧ Ternary (T' i)) → A = (a+1) • T - a • T' →
        TotallyUnimodular T ∧ TotallyUnimodular T' ∧ (overQ (T-T')).rank ≤ 1) ∧
    (∀ T : Mat ℤ p n, (∀ i, Ternary (T i)) → ¬TotallyUnimodular T →
      ∃ (k : ℕ) (I : Fin k → Fin p) (J : Fin k → Fin n), |(T.submatrix I J).det| = 2) := by
  refine ⟨?_, fun T ht hn ↦ Classical.byContradiction fun h ↦ hn (GroupOptimization.Affine.NoTwo.tu
    (fun k I J he ↦ h ⟨k, I, J, he⟩) ht)⟩
  rintro a _ T T' ha h ht rfl
  change ∀ k (I : Fin k → Fin p) (J : Fin k → Fin n), GroupOptimization.Affine.Allowed a (((a+1) • T - a • T').submatrix I J).det at h
  exact GroupOptimization.Affine.endpoints ha (fun i ↦ (ht i).1) (fun i ↦ (ht i).2) (by simpa [GroupOptimization.Affine.Alphabet, GroupOptimization.Affine.line, smul_sub, add_smul, add_comm, add_sub_assoc] using h)

end GroupOptimization.GroupConstrainedIP
