import GeneralDeltaChallenges.SignedPairs
import GeneralDeltaChallenges.SingleGain

/-! # Regularity from unimodular exports on private circuits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open Circuits Cap

variable {N h r : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ)

def SmallExports : Prop := ∀ z, Circuit (null M) z → mass (P *ᵥ z) ≤ 2

def DirectedExports : Prop :=
  ∃ η : Fin r → ℤ, Signs η ∧ ∀ z, Circuit (null M) z → η ⬝ᵥ (P *ᵥ z) = 0

def TUExports : Prop :=
  ∀ {J : Type} [Fintype J] (f : J → Fin N → ℤ), (∀ j, Circuit (null M) (f j)) →
    (Matrix.of fun i j ↦ (P *ᵥ f j) i).IsTotallyUnimodular

def ExportSigning : Prop :=
  ∀ {N h r : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ),
    SmallExports M P → DirectedExports M P → TUExports M P

def ExportRegular : Prop :=
  ∀ {N h r : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ),
    M.IsTotallyUnimodular → TUExports M P → rho (rowSpace M ⊔ rowSpace P) ≤ 1

def PinFunctional : Prop :=
  ∀ {N h : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (g : Fin N → ℤ) (k : ℕ),
    M.IsTotallyUnimodular → M *ᵥ (1 : Fin N → ℤ) = 0 → g ⬝ᵥ (1 : Fin N → ℤ) = 0 →
    (∀ x : Fin N → ℤ, (∀ i, x i = 0 ∨ x i = 1) → M *ᵥ x = 0 → g ⬝ᵥ x ≤ (k : ℤ)) →
      ∃ S : Finset (Fin N), S.card ≤ 2*k ∧ ∀ x : Fin N → ℤ, M *ᵥ x = 0 →
        (∀ i ∈ S, x i = 0) → g ⬝ᵥ x = 0

def ExportPin : Prop :=
  ∀ {N h r : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ) (k : ℕ),
    M.IsTotallyUnimodular → SmallExports M P →
    M *ᵥ (1 : Fin N → ℤ) = 0 → P *ᵥ (1 : Fin N → ℤ) = 0 →
    ∀ η : Fin r → ℤ, Signs η →
    (∀ x : Fin N → ℤ, (∀ i, x i = 0 ∨ x i = 1) → M *ᵥ x = 0 → η ⬝ᵥ (P *ᵥ x) ≤ (k : ℤ)) →
      ∃ S : Finset (Fin N), S.card ≤ 2*k ∧
        rho (rowSpace (Gain.restrictCols (univ \ S) M) ⊔
          rowSpace (Gain.restrictCols (univ \ S) P)) ≤ 1

end GroupOptimization.GeneralDeltaIP.Flow
