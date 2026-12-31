import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Nat.Factorial.Basic

/-! # Conformal gain splitting and a labelled half-step

The gain hypotheses of 72704d8a4393e060. The Bézout identity expresses
primitivity of an integral direction. Each finite sum has the same weak
sign as the original word on every coordinate, with zero at zero entries.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)

/-- The gain of every piece is a positive bounded multiple of the same
primitive direction. Their sum specifies the total multiple. -/
def Splits (B : ℕ) : Prop :=
  ∀ u : Fin N → ℤ, T *ᵥ u = 0 → W *ᵥ u ≠ 0 →
    ∃ (p q : Fin r → ℤ) (k : ℕ) (v : Fin k → Fin N → ℤ) (w : Fin k → ℕ),
      q ⬝ᵥ p = 1 ∧ ∑ i, v i = u ∧
      ∀ i, T *ᵥ v i = 0 ∧ W *ᵥ v i = (w i : ℤ) • p ∧
        (1 ≤ w i ∧ w i ≤ B) ∧
        ∀ j, (0 ≤ u j → 0 ≤ v i j) ∧ (u j ≤ 0 → v i j ≤ 0)

/-- The same fixed multiplier works for all target directions. -/
def FullGains (d : ℕ) : Prop :=
  ∀ z : Fin r → ℤ, ∃ u, T *ᵥ u = 0 ∧ W *ᵥ u = (d.factorial : ℤ) • z

/-- Multiplicities of labels are integral, including on signed differences. -/
def label {G : Type} [AddCommGroup G] (γ : Fin N → G) (x : Fin N → ℤ) : G :=
  ∑ i, x i • γ i

/-- A half-step stays in the interval between zero and the starting word. -/
def Halves {G : Type} [AddCommGroup G] (γ : Fin N → G) (m : ℕ) : Prop :=
  ∀ (u : Fin N → ℤ) (z : Fin r → ℤ), T *ᵥ u = 0 → label γ u = 0 →
    W *ᵥ u = (2 * (m : ℤ)) • z →
    ∃ v, T *ᵥ v = 0 ∧ label γ v = 0 ∧ W *ᵥ v = (m : ℤ) • z ∧
      ∀ i, min 0 (u i) ≤ v i ∧ v i ≤ max 0 (u i)

def Halving : Prop :=
  ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G) (B m : ℕ), 0 < B → Splits T W B →
      let K := Fintype.card G * B
      K * K.factorial ∣ m → 0 < m → Halves T W γ m

end GroupOptimization.GeneralDeltaIP.Gain
