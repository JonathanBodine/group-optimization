import GeneralDeltaChallenges.LiftInduction

/-!
# Splitting and lifting on a class of equation spaces

Membership depends only on the rational row space. Both raw minor
bounds are explicit, including for a presentation which is not
saturated. Restriction may discard redundant equations and gains.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset Module

abbrev Family := (N : ℕ) → Submodule ℚ (Fin N → ℚ) → Prop

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)

structure Frame (d : ℕ) : Prop where
  top : MaxMinors T d
  joint : MaxMinors (fromRows T W) d

def signedCols (T : Matrix (Fin h) (Fin N) ℤ) (s : Fin N → ℤ) : Matrix (Fin h) (Fin N) ℤ :=
  Matrix.of fun i j ↦ T i j * s j

def Fits (P : Family) (T : Matrix (Fin h) (Fin N) ℤ) : Prop := P N (Cap.rowSpace T)

def CopyClosed (P : Family) : Prop :=
  ∀ {N h n : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits P T →
    ∀ (s : Fin N → ℤ), (∀ i, |s i| = 1) → ∀ π : Fin n → Fin N,
      Function.Surjective π → Fits P ((signedCols T s).submatrix id π)

def ClassSplitting (P : Family) (a d : ℕ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ), r ≤ a → Frame T W d → Fits P T → Splits T W B

def ClassWords (P : Family) (a d B : ℕ) : Prop :=
  ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    r ≤ a → Frame T W d → Fits P T → WordCuts T W B

def ClassRounding (P : Family) (a d : ℕ) : Prop :=
  ∀ c : ℕ, ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ a → Frame T W d → Fits P T →
      ∀ z, (∀ i, z i = 0 ∨ z i = 1) → T *ᵥ z = 0 →
      ∀ {m : ℕ} (f : Fin m → Fin N → ℤ), Maximum T z f → OnParts T W f c L ε

def ClassReduction : Prop :=
  ∀ (P : Family) (a d : ℕ), CopyClosed P → ClassRounding P a d → ClassSplitting P a d

def SharpCompression : Prop :=
  ∀ {N h r a d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    Cap.rho (Cap.rowSpace T) ≤ d → Cap.rho (Cap.rowSpace T ⊔ Cap.rowSpace W) ≤ d →
    finrank ℚ ↥(Cap.rowSpace T ⊔ Cap.rowSpace W) - finrank ℚ ↥(Cap.rowSpace T) ≤ a →
    ∃ (t s : ℕ) (U : Matrix (Fin t) (Fin N) ℤ) (V : Matrix (Fin s) (Fin N) ℤ),
      s ≤ a ∧ Frame U V d ∧ Cap.rowSpace U = Cap.rowSpace T ∧
        Cap.rowSpace U ⊔ Cap.rowSpace V = Cap.rowSpace T ⊔ Cap.rowSpace W

def ClassLift (P : Family) (a d : ℕ) : Prop :=
  ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ a → Frame T W d → Fits P T →
      ∀ (x : Fin N → ℝ) (p : Fin r → ℤ),
        (∀ i, 0 ≤ x i ∧ x i ≤ ε) → realMatrix T *ᵥ x = 0 →
        realMatrix W *ᵥ x = (L : ℝ) • realGain p →
        ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

def PinLift (P : Family) (a d c : ℕ) : Prop :=
  ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      Frame T W d → ∀ F S : Finset (Fin N), S.card ≤ c → gainRank T W (F \ S) ≤ a →
      Fits P (restrictCols (F \ S) T) →
      ∀ (x : Fin N → ℝ) (p : Fin r → ℤ), On F x →
        (∀ i, 0 ≤ x i ∧ x i ≤ ε) → realMatrix T *ᵥ x = 0 →
        realMatrix W *ᵥ x = (L : ℝ) • realGain p →
        ∃ y : Fin N → ℤ, On (F \ S) y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧
          T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

def PinReduction : Prop :=
  ∀ (P : Family) (a d c : ℕ), ClassLift P a d → PinLift P a d c

end GroupOptimization.GeneralDeltaIP.Gain
