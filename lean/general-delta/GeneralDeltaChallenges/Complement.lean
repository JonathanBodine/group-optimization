import GeneralDeltaChallenges.Panels

/-! # Complementary rows and the stacked minor bound

A greedy scan can keep independent rows H and add only rows of K.
For the gain step, K is a scaled chart for the enlarged row space.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

def stack {N p q : ℕ} (H : Matrix (Fin p) (Fin N) ℤ)
    (K : Matrix (Fin q) (Fin N) ℤ) : Matrix (Fin (p+q)) (Fin N) ℤ :=
  Matrix.of (Fin.append H K)

structure Additional {N p q r : ℕ} (H : Matrix (Fin p) (Fin N) ℤ)
    (K : Matrix (Fin q) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ) : Prop where
  selected : ∃ f : Fin r → Fin q, P = K.submatrix f id
  full : LinearIndependent ℚ (overQ (stack H P)).row
  span : Cap.rowSpace (stack H P) = Cap.rowSpace H ⊔ Cap.rowSpace K

/-- The bound for appending chart rows to an independent TU matrix.
The chart pivot need not be prescribed in advance. -/
def StackedBound : Prop :=
  ∀ {N h q r C a : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (K : Matrix (Fin q) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ) (I : Fin q → Fin N),
    T.IsTotallyUnimodular → Cap.rowSpace T ≤ Cap.rowSpace K →
    0 < a → K.submatrix id I = (a : ℤ) • (1 : Matrix (Fin q) (Fin q) ℤ) →
    Cap.rho (Cap.rowSpace K) ≤ C → Additional T K W →
    (∃ J, ((fromRows T W).submatrix id J).det ≠ 0) ∧
    (∀ J, ((fromRows T W).submatrix id J).det.natAbs ≤ C * a^r)

end GroupOptimization.GeneralDeltaIP.Gain
