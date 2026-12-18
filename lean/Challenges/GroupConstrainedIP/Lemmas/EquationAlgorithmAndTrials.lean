import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.TrialData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open OrderedRow

variable {p n k : ℕ}

/-- Before Claim G.A, rⱼ(h) for A = Hⱼ counts the largest number of nonzero
nonnegative integral kernel summands of h. For h ≥ 0 each summand contributes
at least one to the sum of its coordinates, so the maximum is finite. -/
def summandCount {ι : Type} (A : Matrix ι (Fin n) ℤ) (h : Vec ℤ n) : ℕ :=
  sSup {r | ∃ v : Fin r → Vec ℤ n, (∑ i, v i) = h ∧
    ∀ i, 0 ≤ v i ∧ v i ≠ 0 ∧ A *ᵥ v i = 0}

/-- Claim G.A (Earlier stages). In the proof of Lemma 10.2 work in the nonnegative orthant,
with h in the new kernel and the length bounds known through the preceding stage.
Then r_{j−1}(h) ≤ (2D²Λ_{j−1}+1)r_j(h). -/
theorem earlierStages :
    ∀ (D : ℕ) (T : Mat ℤ p n) (w : Fin k → OrderedRow n), Normalized T w D →
      ∀ (i : Fin k) (h : Vec ℤ n), 0 ≤ h →
        let j := i.val + 1
        let previous := H T w i.val i.isLt.le
        let current := H T w j i.isLt
        (∀ r (hr : r < j), LengthBound (H T w r (hr.le.trans i.isLt)) (Λ D r)) →
        current *ᵥ h = 0 → summandCount previous h ≤
          (2 * D^2 * Λ D (j-1) + 1) * summandCount current h := by
  sorry

/-- Claim G.B (Enforcing the rows). In the proof of Lemma 10.2 assume h is nonnegative
in the normalized stage-j kernel. Deleting coordinates of total h-weight at most
(Λ_j − 1)r_j(h) enforces the added rows on the remaining nonnegative subvectors. -/
theorem enforcingRows :
    ∀ (D : ℕ) (T : Mat ℤ p n) (w : Fin k → OrderedRow n), Normalized T w D →
      ∀ j (hj : j ≤ k) (h : Vec ℤ n), 0 ≤ h →
        let A := H T w j hj
        A *ᵥ h = 0 → ∃ S : Finset (Fin n),
          (∑ a ∈ S, (h a).toNat) ≤ (Λ D j - 1) * summandCount A h ∧
          ∀ y, 0 ≤ y → y ≤ h → T *ᵥ y = 0 → (∀ a ∈ S, y a = 0) → A *ᵥ y = 0 := by
  sorry

/-- Lemma G.1 (Trying unverified equations). Run Section 10 on the supplied coordinate
box with coefficient and step guards. Verify every returned point before reuse and
against the original problem at exit. At every verification site, test arbitrary
candidates with the same verifier. Even without the height promises,
the trial takes polynomial time in the dimensions and R on numbers of polynomial bit
length and returns a feasible point or nothing. With the promises it optimizes if feasible. -/
theorem tryingUnverifiedEquations :
    ∀ k D : ℕ, 1 ≤ D → ∃ q : Trial.Program, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ (I : Center.Data) (R j : ℕ) (w : Fin j → OrderedRow I.n),
        (I.L.G ≃+ G) → TotallyUnimodular I.sys.T → j ≤ k →
        (∀ a, ∃ l u, I.sys.lower a = some l ∧ I.sys.upper a = some u ∧ u - l ≤ R) →
        ∃ ans, Trial.Run q d e I w D R ans := by
  sorry

end GroupOptimization.GroupConstrainedIP
