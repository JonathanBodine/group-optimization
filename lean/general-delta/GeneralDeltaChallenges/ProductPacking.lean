import GeneralDeltaChallenges.PositivePacking

/-!
# Product packing for two classes of witnesses

Pair a fractional packing with an integral packing. If each pair
dominates a nonnegative witness in one of two bounded classes, then
one of the two original packings has bounded size.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

def ProductPacking : Prop :=
  ∀ {N b m : ℕ} {I : Type} [Fintype I] (P Q : (Fin N → ℤ) → Prop)
    (f : I → Fin N → ℤ) (g : Fin m → Fin N → ℤ) (w : I → ℝ),
    Packed P b → Packed Q b → (∀ i, 0 ≤ w i) →
    (∀ i a, 0 ≤ f i a) → (∀ j a, 0 ≤ g j a) →
    (∀ a, ∑ i, w i * (f i a : ℝ) ≤ 1) → (∀ a, ∑ j, g j a ≤ 1) →
    (∀ i j, ∃ x, (P x ∨ Q x) ∧ ∀ a, 0 ≤ x a ∧ x a ≤ f i a + g j a) →
    (∑ i, w i) ≤ 4 * (b : ℝ) ∨ m ≤ 4 * b

end GroupOptimization.GeneralDeltaIP.Gain
