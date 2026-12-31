import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic

/-! # Halving a scalar gain with zero total label

The batching argument at the start of fact 72704d8a4393e060.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

def Batching : Prop :=
  ∀ {ι G : Type} [AddCommGroup G] [Fintype G] (s : Finset ι) (γ : ι → G)
    (w : ι → ℕ) (B m : ℕ), 0 < B → (∀ i ∈ s, 1 ≤ w i ∧ w i ≤ B) →
    ∑ i ∈ s, γ i = 0 →
    let K := Fintype.card G * B
    K * K.factorial ∣ m → 0 < m → 2 * m ∣ ∑ i ∈ s, w i →
    ∃ t ⊆ s, ∑ i ∈ t, γ i = 0 ∧ 2 * ∑ i ∈ t, w i = ∑ i ∈ s, w i

end GroupOptimization.GeneralDeltaIP.Gain
