import GeneralDeltaChallenges.PartPinning
import GeneralDeltaChallenges.PositivePacking

/-! # Theorem 7.6, binary rounding on TU sections and signed-copy splitting -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Matrix Finset

/-- Part 1. The exceptional set may be arbitrarily large, subject only to
its total fractional load. The rank and minor assumptions are on the stack. -/
def SectionRounding : Prop :=
  ∀ r d : ℕ, 0 < r → 0 < d → ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ ε ≤ 1 ∧ 0 < L ∧
    ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    MaxMinors (fromRows T W) d → ∀ H P : Finset (Fin N), P ⊆ H →
    Cap.rho (Cap.rowSpace (restrictCols (H \ P) T)) ≤ 1 →
    ∀ (x : Fin N → ℝ) (p : Fin r → ℤ), On H x →
    (∀ i, 0 ≤ x i ∧ x i ≤ ε) → (∑ i ∈ P, x i) ≤ ε →
    realMatrix T *ᵥ x = 0 → realMatrix W *ᵥ x = (L : ℝ) • realGain p →
    ∃ z : Fin N → ℤ, On (H \ P) z ∧ (∀ i, z i = 0 ∨ z i = 1) ∧
      T *ᵥ z = 0 ∧ W *ᵥ z = (L : ℤ) • p

/-- A column copy map sends each copy to its physical coordinate and
records its sign. Surjectivity guarantees nonempty copy groups. -/
def copied {N h n : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (π : Fin n → Fin N)
    (τ : Fin n → ℤ) := signedCols (T.submatrix id π) τ

def CopyTest {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (ε : ℝ) (L : ℕ) : Prop :=
  ∀ {n : ℕ} (π : Fin n → Fin N), Function.Surjective π →
    ∀ τ : Fin n → ℤ, (∀ i, |τ i| = 1) →
    let U := copied T π τ
    let V := copied W π τ
    ∀ σ : Fin n → ℤ, (∀ i, |σ i| = 1) → ∀ J : Finset (Fin n),
      U *ᵥ (fun i => if i ∈ J then 1 else 0) = 0 → PackLimit U J r →
    ∀ (x : Fin n → ℝ) (p : Fin r → ℤ), On J x → (∀ i, 0 ≤ x i ∧ x i ≤ ε) →
      realMatrix (signedCols U σ) *ᵥ x = 0 →
      realMatrix (signedCols V σ) *ᵥ x = (L : ℝ) • realGain p →
    ∃ z : Fin n → ℤ, On J z ∧ (∀ i, z i = 0 ∨ z i = 1) ∧
      signedCols U σ *ᵥ z = 0 ∧ signedCols V σ *ᵥ z = (L : ℤ) • p

/-- Part 3 has a single splitting bound for the given parameters,
uniform over all stacks satisfying the signed-copy test. -/
def CopySplitting : Prop :=
  ∀ (r d : ℕ) (ε : ℝ) (L : ℕ), 0 < r → 0 < d → 0 < ε → ε ≤ 1 → 0 < L →
    ∃ B : ℕ, 0 < B ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), MaxMinors (fromRows T W) d →
      CopyTest T W ε L → Splits T W B

/-- Part 2 is the existing TU splitting theorem for a rank ceiling. -/
def RoundingAndSplitting : Prop := SectionRounding ∧ GeneralSplitting ∧ CopySplitting

end GroupOptimization.GeneralDeltaIP.Paper.S7
