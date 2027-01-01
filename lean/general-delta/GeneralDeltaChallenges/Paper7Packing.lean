import GeneralDeltaChallenges.PositivePacking

/-! # Lemma 7.4, fractional packing of positive TU circuits -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix Gain

/-- The indicator of an inclusion-minimal nonempty support in the
nonnegative real kernel, without imposing any integer equation on it. -/
def Circuit {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (x : Fin N → ℤ) : Prop :=
  (∀ i, x i = 0 ∨ x i = 1) ∧
  (∃ y : Fin N → ℝ, (∀ i, 0 ≤ y i) ∧ y ≠ 0 ∧ realMatrix T *ᵥ y = 0 ∧
    ∀ i, y i = 0 ↔ x i = 0) ∧
  ∀ y : Fin N → ℝ, (∀ i, 0 ≤ y i) → y ≠ 0 → realMatrix T *ᵥ y = 0 →
    (∀ i, x i = 0 → y i = 0) → ∀ i, y i = 0 → x i = 0

/-- Lemma 7.4. Since the columns carry indicators, unit load with unit
weights says exactly that the chosen circuits are pairwise disjoint. -/
def CircuitPacking : Prop :=
  ∀ K : ℕ, ∃ P : ℕ, 0 < P ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ),
    T.IsTotallyUnimodular →
    (∀ x, Circuit T x → T *ᵥ x = 0) ∧
    ((∀ (m : ℕ) (x : Fin m → Fin N → ℤ), (∀ i, Circuit T (x i)) →
      (∀ j, ∑ i, x i j ≤ 1) → m ≤ K) → Packed (Circuit T) P)

end GroupOptimization.GeneralDeltaIP.Paper.S7
