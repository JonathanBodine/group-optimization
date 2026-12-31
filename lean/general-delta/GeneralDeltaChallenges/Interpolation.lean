import GeneralDeltaChallenges.Halving
import Mathlib.Basic.Real.Basic

/-! # Prescribed-label interpolation, 72704d8a4393e060

Prices are minimized. We allow a real convex mixture, integral gains
and arbitrary pins, including singleton intervals at one.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

structure Box (N : ℕ) where
  lower : Fin N → ℤ
  upper : Fin N → ℤ
  bounds : ∀ i, 0 ≤ lower i ∧ lower i ≤ upper i ∧ upper i ≤ 1

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

def Box.Contains (I : Box N) (x : Fin N → ℤ) : Prop :=
  ∀ i, I.lower i ≤ x i ∧ x i ≤ I.upper i

def period (a B d : ℕ) : ℕ :=
  let K := a * B
  K * K.factorial * d.factorial * a.factorial

def modulus (r a B d : ℕ) : ℕ := 4 * (r + 1) * period a B d

/-- A prescribed label is imposed in addition to all gain congruences. -/
def InterpolationAt (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G) (S : ℕ) : Prop :=
  ∀ (I : Box N) (f : Fin h → ℤ) (t : Fin r → ℤ) (g : G) (c : Fin N → ℤ)
    {ι : Type} [Fintype ι] (x : ι → Fin N → ℤ) (w : ι → ℝ),
    (∀ i, I.Contains (x i) ∧ T *ᵥ x i = f ∧ label γ (x i) = g ∧
      ∃ z : Fin r → ℤ, W *ᵥ x i = t + (S : ℤ) • z) →
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    (∀ j, ∑ i, w i * ((W *ᵥ x i) j : ℝ) = (t j : ℝ)) →
    ∃ y, I.Contains y ∧ T *ᵥ y = f ∧ label γ y = g ∧ W *ᵥ y = t ∧
      ((c ⬝ᵥ y : ℤ) : ℝ) ≤ ∑ i, w i * ((c ⬝ᵥ x i : ℤ) : ℝ)

/-- The residue period is independent of the right side, prices and pins. -/
def Interpolation : Prop :=
  ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G) (B d : ℕ), 0 < B → 0 < d → 0 < r →
    Splits T W B → FullGains T W d →
    InterpolationAt T W γ (modulus r (Fintype.card G) B d)

end GroupOptimization.GeneralDeltaIP.Gain
