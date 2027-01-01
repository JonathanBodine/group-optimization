import GeneralDeltaChallenges.AstraPackingUniform
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Hyperplane and polynomial tests for the word levels -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

def Margin (T : Matrix (Fin h) (Fin N) ℤ) (θ : ℝ) :=
  ∃ y, realMatrix T *ᵥ y = 0 ∧ ∀ i, θ ≤ y i ∧ y i ≤ 1-θ

def Covered (S : Set (Fin r → ℝ)) (m : ℕ) :=
  ∃ (a : Fin m → Fin r → ℝ) (b : Fin m → ℝ),
    (∀ i, a i ≠ 0) ∧ ∀ x ∈ S, ∃ i, a i ⬝ᵥ x = b i

def Covers (k d : ℕ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ 1/2 → ∀ m : ℕ, 0 < m → ∃ H : ℝ, 0 < H ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      0 < r → r ≤ k → BoundedStack T W d → Margin T θ →
      Covered (sites T W univ 1) m → ¬ Wide (continuousGains T W) H

def Polynomials (k d : ℕ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ 1/2 → ∃ H : ℝ, 0 < H ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      0 < r → r ≤ k → BoundedStack T W d → Margin T θ →
      ∀ (m : ℕ) (P : MvPolynomial (Fin r) ℝ), 0 < m → P.totalDegree ≤ m → P ≠ 0 →
      (∀ x ∈ sites T W univ 1, MvPolynomial.eval x P = 0) →
      ¬ Wide (continuousGains T W) (H*m)

def Equivalence : Prop :=
  ∀ k d : ℕ, 0 < k → 0 < d →
    (Covers k d ↔ Polynomials k d) ∧ (Polynomials k d ↔ SmallLift k d) ∧
    (Covers k d → TUSplitting (k+1) d)

end GroupOptimization.GeneralDeltaIP.AstraPacking