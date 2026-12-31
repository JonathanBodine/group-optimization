import GeneralDeltaChallenges.GainSeparation
import GeneralDeltaChallenges.SmallDiagonal

/-! # Choosing a local modification that preserves all the gains -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

def Interior (F : Finset (Fin N)) (δ : ℝ) (x : Fin N → ℝ) :=
  On F x ∧ ∀ i ∈ F, δ ≤ x i ∧ x i ≤ 1

def Modify (T : Matrix (Fin h) (Fin N) ℤ) (F S A : Finset (Fin N)) (δ H : ℝ) :=
  S ⊆ F ∧ ∀ x, Interior F δ x → realMatrix T *ᵥ x = 0 →
    ∃ y, On S y ∧ Load y H ∧ realMatrix T *ᵥ y = 0 ∧ ∀ i ∉ A, y i = x i

def Overlap {t : ℕ} (A : Fin t → Finset (Fin N)) (b : ℕ) :=
  ∀ i, (univ.filter fun j ↦ i ∈ A j).card ≤ b

def SmallError : Prop :=
  ∀ {N h t b : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (F : Finset (Fin N)) (A : Fin t → Finset (Fin N)) (H : ℝ),
    0 ≤ H → Overlap A b →
    ∀ e : Fin t → Fin N → ℝ,
      (∀ i, On F (e i) ∧ On (A i) (e i) ∧ realMatrix T *ᵥ e i = 0 ∧ ∀ j, |e i j| ≤ H) →
      ∀ f : (Fin N → ℝ) →ₗ[ℝ] ℝ,
        (∀ x, On F x → realMatrix T *ᵥ x = 0 → (∀ i, |x i| ≤ 1) → f x ≤ 1) →
        ∑ i, |f (e i)| ≤ 1 + (b : ℝ)*H

def KeepGain : Prop :=
  ∀ a b : ℕ, ∀ δ H : ℝ, 0 < δ → δ ≤ 1/2 → 1 ≤ H →
    ∃ t : ℕ, ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ) (F : Finset (Fin N))
      (S A : Fin t → Finset (Fin N)),
      r ≤ a → Overlap A b → (∀ i, Modify T F (S i) (A i) δ H) →
      ∀ z, On F z → (∀ i ∈ F, 2*δ ≤ z i ∧ z i ≤ 1/2) → realMatrix T *ᵥ z = 0 →
      ∃ i y, On (S i) y ∧ Load y H ∧ realMatrix T *ᵥ y = 0 ∧
        realMatrix W *ᵥ y = realMatrix W *ᵥ z

end GroupOptimization.GeneralDeltaIP.Terrain
