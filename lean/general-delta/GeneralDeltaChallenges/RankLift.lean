import GeneralDeltaChallenges.LiftBox

/-!
# Rank reduction for small lifts

The rank is measured on the retained labels, after discarding equations
that become dependent. The determinant bound may grow as a function of
the lower gain rank and the original bound. Neither ambient dimension
appears in that function.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset Module

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)

def restrictCols (F : Finset (Fin N)) {J : Type} (A : Matrix J (Fin N) ℤ) :
    Matrix J (Fin F.card) ℤ := A.submatrix id (F.orderEmbOfFin rfl)

/-- Dimension of the image by W on the kernel of T supported on F. -/
def gainRank (F : Finset (Fin N)) : ℕ :=
  finrank ℚ ↥(Cap.rowSpace (restrictCols F T) ⊔ Cap.rowSpace (restrictCols F W)) -
    finrank ℚ ↥(Cap.rowSpace (restrictCols F T))

def roundCap (a d : ℕ) := d * d.factorial ^ a

/-- Rounding in the full box. The output can use all columns. -/
def SmallLift (a d : ℕ) : Prop :=
  ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ a → BoundedStack T W d →
      ∀ (x : Fin N → ℝ) (p : Fin r → ℤ),
        (∀ i, 0 ≤ x i ∧ x i ≤ ε) → realMatrix T *ᵥ x = 0 →
        realMatrix W *ᵥ x = (L : ℝ) • realGain p →
        ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

/-- Restrict a stack, remove row dependencies and use a bounded chart.
Only the two row spaces of the restriction must be preserved. -/
def CompressedStack : Prop :=
  ∀ {N h r a d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    T.IsTotallyUnimodular → Cap.rho (Cap.rowSpace T ⊔ Cap.rowSpace W) ≤ d →
    finrank ℚ ↥(Cap.rowSpace T ⊔ Cap.rowSpace W) - finrank ℚ ↥(Cap.rowSpace T) ≤ a →
    ∃ (t s : ℕ) (U : Matrix (Fin t) (Fin N) ℤ) (V : Matrix (Fin s) (Fin N) ℤ),
      s ≤ a ∧ BoundedStack U V (roundCap a d) ∧ Cap.rowSpace U = Cap.rowSpace T ∧
        Cap.rowSpace U ⊔ Cap.rowSpace V = Cap.rowSpace T ⊔ Cap.rowSpace W

/-- A lift may be rounded after deleting up to c columns whenever
the gain rank on the remaining support is at most a. -/
def ThinLift (a d c : ℕ) : Prop :=
  ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      BoundedStack T W d → ∀ F S : Finset (Fin N), S.card ≤ c → gainRank T W (F \ S) ≤ a →
      ∀ (x : Fin N → ℝ) (p : Fin r → ℤ), On F x →
        (∀ i, 0 ≤ x i ∧ x i ≤ ε) → realMatrix T *ᵥ x = 0 →
        realMatrix W *ᵥ x = (L : ℝ) • realGain p →
        ∃ y : Fin N → ℤ, On (F \ S) y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧
          T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

def ThinReduction : Prop := ∀ a d c, SmallLift a (roundCap a d) → ThinLift a d c

def GeneralLift : Prop := ∀ a d, 0 < d → SmallLift a d

end GroupOptimization.GeneralDeltaIP.Gain
