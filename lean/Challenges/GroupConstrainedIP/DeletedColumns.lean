module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.IntervalOptimization
public import Challenges.GroupConstrainedIP.Lemmas.RowData

/-!
# Proposition 15.2. Unknown deleted columns
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

variable {p n : ℕ}

/-- Proposition 15.2. Delete columns J of rank at most h. At most one of them may have an entry
larger than Φ in absolute value. In the remaining columns, the deleted rows R
have rank at most k. The other rows form a TU matrix, and adding back any one
row of R gives absolute determinants at most ω at every order. -/
def DeletedColumnPromise (A : Matrix (Fin p) (Fin n) ℤ) (h k ω Φ : ℕ) : Prop :=
  ∃ (J : Finset (Fin n)) (R : Finset (Fin p)),
    CorrectPair A h k ω J R ∧
    Set.Subsingleton {j | j ∈ J ∧ ∃ i, Φ < (A i j).natAbs}

/-- Proposition 15.2 (Unknown deleted columns).
For fixed G, positive h, k, ω and polynomial Φ ≥ ω, optimize the labelled problem with intervals
on x and Ax in deterministic strongly polynomial time under the three deletion promises. Neither J
nor R is given. All three outcomes of Theorem 1.1 are required. -/
theorem deletedColumns
    (h k ω : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k) (hω : 1 ≤ ω)
    (Φ : MvPolynomial (Fin 2) ℤ) (hΦ : ∀ p n, (ω : ℤ) ≤ columnBound Φ p n) :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (A : Matrix (Fin p) (Fin n) ℤ) (l u : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → DeletedColumnPromise A h k ω (columnBound Φ p n).toNat →
        Solves q d e (p + n + L.m) (boxInput L c A l u l' u')
          (BoxOptimum L c A l u l' u') := by
  sorry

end GroupConstrainedIP
end GroupOptimization
