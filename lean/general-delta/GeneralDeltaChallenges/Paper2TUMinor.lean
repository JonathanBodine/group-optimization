import GeneralDeltaChallenges.SignCode

/-! # Lemma 2.10(2), recognition with a violating minor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open Matrix Polyhedra GroupSFM.Machine GroupConstrainedIP

namespace Minor

variable {r s : ℕ}

/-- The masks identify exactly the row and column sets of a square
submatrix. The absolute determinant is independent of their order. -/
def Violation (D : Mat ℤ r s) (R : Finset (Fin r)) (C : Finset (Fin s)) : Prop :=
  ∃ (k : ℕ) (i : Fin k → Fin r) (j : Fin k → Fin s),
    Function.Injective i ∧ Function.Injective j ∧
    R = Finset.univ.image i ∧ C = Finset.univ.image j ∧
    1 < |(D.submatrix i j).det|

def verdict (D : Mat ℤ r s) (out : Value) : Prop :=
  ∃ (b : Bool) (R : Finset (Fin r)) (C : Finset (Fin s)),
    out = .pair (.bit b) (.pair (.mask R) (.mask C)) ∧
    (b = true ↔ D.IsTotallyUnimodular) ∧ (b = false → Violation D R C)

def input (D : Mat ℤ r s) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.idx s) (.integerMatrix D))

def rowInput (A : Mat ℤ r s) (v : Fin s → ℤ) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.idx s) (.pair (.integerMatrix A) (.integerVector v)))

end Minor

/-- Both programs return the decision and exhibit a violating square
on rejection. The second accepts the row separately. Its promise is
weaker than the manuscript's and requires no identity block in A. -/
def TUWithMinor : Prop :=
  (∃ (q : ICode) (d e : ℕ), ∀ {r s : ℕ} (D : Mat ℤ r s),
    (∀ i j, Ternary (D i j)) →
    Runs q d e (r+s) (Minor.input D) (Minor.verdict D)) ∧
  (∃ (q : ICode) (d e : ℕ), ∀ {r s : ℕ} (A : Mat ℤ r s) (v : Fin s → ℤ),
    TotallyUnimodular A → (∀ j, Ternary (v j)) →
    Runs q d e (r+s+1) (Minor.rowInput A v) (Minor.verdict (SignTable.stack A v)))

end GroupOptimization.GeneralDeltaIP.Paper.S2
