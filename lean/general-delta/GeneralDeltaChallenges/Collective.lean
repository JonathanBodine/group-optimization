import GeneralDeltaChallenges.PartPinning

/-!
# Gain rank on the union of supports of nonnegative kernel vectors

Zeros imposed by nonnegativity may include more coordinates than the
explicit pins. Keeping the collective support accounts for these extra
zeros without counting them as paid pins.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset
open scoped Classical

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N))

def Cone (x : Fin N → ℝ) : Prop :=
  On F x ∧ (∀ j, 0 ≤ x j) ∧ realMatrix T *ᵥ x = 0

def collective : Finset (Fin N) :=
  F.filter fun j ↦ ∃ x, Cone T F x ∧ 0 < x j

def CollectiveLoss : Prop :=
  ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (F : Finset (Fin N)) (a : Fin r → ℤ), a ≠ 0 →
    (∀ x, Cone T F x → realGain a ⬝ᵥ (realMatrix W *ᵥ x) = 0) →
    gainRank T W (collective T F) < r

def TUAnnihilation : Prop :=
  ∀ r d M : ℕ, 0 < d → 0 < M → ∃ c : ℕ, ∀ {N h : ℕ}
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    Fits TUFamily T → Cap.rho (Cap.rowSpace T ⊔ Cap.rowSpace W) ≤ d →
    ∀ a : Fin r → ℤ,
      (∀ x : Fin N → ℤ, (∀ i, x i = 0 ∨ x i = 1) → T *ᵥ x = 0 →
        (∀ j, (M : ℤ) ∣ (W *ᵥ x) j) → a ⬝ᵥ (W *ᵥ x) = 0) →
      ∃ S : Finset (Fin N), S.card ≤ c ∧
        ∀ x, Cone T (univ \ S) x → realGain a ⬝ᵥ (realMatrix W *ᵥ x) = 0

end GroupOptimization.GeneralDeltaIP.Gain
