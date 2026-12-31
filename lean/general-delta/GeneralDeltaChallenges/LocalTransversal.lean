import GroupOptimization.CongruencySubmodular.Data.Families

/-! # A transversal for nonzero values with local labels

Each table reads at most three membership bits of a set in a ring
family. Uncrossing two choices preserves their total label and value.
At the reference label every joint choice must have total value zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset GroupOptimization.Positive

def LocalTransversal : Prop :=
  ∀ q : ℕ, ∃ k : ℕ, ∀ {G I V : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    [Fintype V] [DecidableEq V], Fintype.card G ≤ q →
    ∀ L : Finset (Finset V), RingFamily L → ∅ ∈ L →
    ∀ scope : I → Finset V, (∀ i, (scope i).card ≤ 3) →
    ∀ A : I → Finset V → Finset (G × ℤ),
      (∀ i, ∀ X ∈ L, (A i X).Nonempty) →
      (∀ i, ∀ X ∈ L, ∀ Y ∈ L, X ∩ scope i = Y ∩ scope i → A i X = A i Y) →
      (∀ i, ∀ X ∈ L, ∀ Y ∈ L, ∀ a ∈ A i X, ∀ b ∈ A i Y,
        ∃ c ∈ A i (X ∩ Y), ∃ d ∈ A i (X ∪ Y), c + d = a + b) →
    ∀ a₀ : I → G × ℤ, (∀ i, a₀ i ∈ A i ∅) →
      (∀ i, ∀ a ∈ A i ∅, a.2 = (a₀ i).2) →
      (∀ X ∈ L, ∀ a : I → G × ℤ, (∀ i, a i ∈ A i X) →
        (∑ i, (a i).1) = ∑ i, (a₀ i).1 → (∑ i, (a i).2) = 0) →
      ∃ P : Finset V, P.card ≤ k ∧ ∀ X ∈ L, ∀ a : I → G × ℤ,
        (∀ i, a i ∈ A i X) → (∑ i, (a i).2) ≠ 0 → (X ∩ P).Nonempty

end GroupOptimization.GeneralDeltaIP.Packing
