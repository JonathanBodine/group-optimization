module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.IntegerData

/-!
# Minor bounds and regular row matroids
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

open Matrix Polyhedra

namespace Regular

/-- Theorems 1.5, 1.6 and 13.1. The row matroid of A is regular if some TU matrix
on the same row set has exactly the same independent row subsets over ℚ. -/
def RegularRows {ι κ : Type} (A : Matrix ι κ ℚ) : Prop :=
  ∃ (r : ℕ) (T : Matrix ι (Fin r) ℤ), T.IsTotallyUnimodular ∧
    ∀ S : Set ι, LinearIndepOn ℚ A.row S ↔ LinearIndepOn ℚ (overQ T).row S

end Regular

namespace IP

variable {ι κ : Type}

/-- Theorem 1.5 bounds only minors of order rank(A), computed over ℚ. -/
def RankMinors [Fintype ι] [Fintype κ] (A : Matrix ι κ ℤ) (Δ : ℕ) : Prop :=
  ∀ (r : ℕ), r = (overQ A).rank →
    ∀ (I : Fin r → ι) (J : Fin r → κ), (A.submatrix I J).det.natAbs ≤ Δ

/-- Corollary 1.7 bounds every square minor. Repeated indices contribute only zeros. -/
def AllMinors (A : Matrix ι κ ℤ) (Δ : ℕ) : Prop :=
  ∀ (r : ℕ) (I : Fin r → ι) (J : Fin r → κ), (A.submatrix I J).det.natAbs ≤ Δ

namespace Near

/-- The submatrix on row set R and column set S in Corollary 1.7. -/
def restrict (A : Matrix ι κ ℤ) (R : Finset ι) (S : Finset κ) :=
  A.submatrix (Subtype.val : R → ι) (Subtype.val : S → κ)

end Near

end IP

namespace GroupConstrainedIP

open IP.Near

/-- Theorem 13.1 and Proposition 15.2. Bound the rank of the deleted columns on all
rows and of the deleted rows on retained columns. Test the remaining block for
regularity with unit rows in Claim 13.A and for total unimodularity in Claim 15.C. -/
def DeletionTest {p n : ℕ} (A : Mat ℤ p n) (h k : ℕ) (J : Finset (Fin n)) (R : Finset (Fin p))
    (test : Matrix ↥(Rᶜ) ↥(Jᶜ) ℤ → Prop) :=
  (overQ (A.submatrix id (Subtype.val : J → Fin n))).rank ≤ h ∧
  (overQ (restrict A R Jᶜ)).rank ≤ k ∧ test (restrict A Rᶜ Jᶜ)

/-- Claim 13.A. A witness for RegularDeletion in Theorem 13.1. After the two
deletions, adjoining the identity on the remaining columns gives (13.1). -/
def RegularDeletionWitness {p n : ℕ} (A : Mat ℤ p n) (h k : ℕ)
    (J : Finset (Fin n)) (R : Finset (Fin p)) :=
  DeletionTest A h k J R fun B ↦
    let I := (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ)
    Regular.RegularRows (overQ (I.fromRows B))

end GroupConstrainedIP

namespace IP

namespace Near

variable {p n : ℕ}

/-- Theorem 13.1. Some pair of deleted sets passes the two rank tests and the
regularity test after adjoining unit rows on the retained columns. -/
def RegularDeletion (A : Mat ℤ p n) (h k : ℕ) : Prop :=
  ∃ J R, GroupConstrainedIP.RegularDeletionWitness A h k J R

end Near

end IP

end GroupOptimization
