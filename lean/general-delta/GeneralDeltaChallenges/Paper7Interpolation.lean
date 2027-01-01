import GeneralDeltaChallenges.Interpolation

/-! # Priced box interpolation (Theorem 7.1)

An integral interval in each coordinate is described by its endpoints.
A label homomorphism is given by its values on the standard basis.
`Gain.Splits` expresses primitive gain directions by Bézout witnesses.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix

/-- The period S* in Section 7, independent of the gain lattice. -/
def period (r a B : ℕ) : ℕ :=
  let b := a * B
  2 * (r + 1) * (b * b.factorial)

/-- Convex combinations of priced, congruent gain sites in any integer box. -/
def PricedAt {N h r : ℕ} {G : Type} [AddCommGroup G]
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G) (S : ℕ) : Prop :=
  ∀ (l u : Fin N → ℤ) (f : Fin h → ℤ) (t : Fin r → ℤ) (g : G) (c : Fin N → ℝ)
    {ι : Type} [Fintype ι] (x : ι → Fin N → ℤ) (w : ι → ℝ),
    (∀ j, l j ≤ u j) →
    (∀ i, x i ∈ Set.Icc l u ∧ T *ᵥ x i = f ∧ Gain.label γ (x i) = g ∧
      ∃ z : Fin r → ℤ, W *ᵥ x i = t + (S : ℤ) • z) →
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    (∀ j, ∑ i, w i * ((W *ᵥ x i) j : ℝ) = (t j : ℝ)) →
    ∃ y, y ∈ Set.Icc l u ∧ T *ᵥ y = f ∧ Gain.label γ y = g ∧ W *ᵥ y = t ∧
      c ⬝ᵥ (fun j => (y j : ℝ)) ≤ ∑ i, w i * (c ⬝ᵥ fun j => (x i j : ℝ))

/-- Theorem 7.1. -/
def Priced : Prop :=
  ∀ {N h r a B : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G), 0 < r → Fintype.card G ≤ a → 0 < B →
    Gain.Splits T W B → PricedAt T W γ (period r a B)

end GroupOptimization.GeneralDeltaIP.Paper.S7
