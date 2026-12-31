import GeneralDeltaChallenges.Coupled

/-!
# Packing on auxiliary coordinates

All limits on disjoint positive words refer to original labels.
For a TU extension with faithful projection, the lifted traces of
a fractional packing of circuits nevertheless carry bounded total load.
-/

open scoped Classical

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

def TraceBound : Prop :=
  ∀ {N h n e k : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
    (π : Fin N → Fin n) (F : Finset (Fin N)),
    Coupled T E π → T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
    PackLimit T F k → ∀ y : Fin n → ℝ,
    realMatrix E *ᵥ y = 0 → On F (y ∘ π) →
    (∀ i, 0 ≤ y (π i) ∧ y (π i) ≤ 1) → ∀ j, |y j| < (k : ℝ) + 1

def TracePacking : Prop :=
  ∀ {N h n e k : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
    (π : Fin N → Fin n) (F : Finset (Fin N)),
    Coupled T E π → T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
    PackLimit T F k → ∀ {ι : Type} [Fintype ι]
    (f : ι → Fin N → ℤ) (g : ι → Fin n → ℝ) (w : ι → ℝ),
    (∀ i, PositiveCircuit T F (f i)) → (∀ i, realMatrix E *ᵥ g i = 0) →
    (∀ i, g i ∘ π = realGain (f i)) → (∀ i, 0 ≤ w i) →
    (∀ j, ∑ i, w i * (f i j : ℝ) ≤ 1) →
    ∀ j, (∑ i, if g i j = 0 then 0 else w i) < 2 * ((k : ℝ) + 1)

end GroupOptimization.GeneralDeltaIP.Gain
