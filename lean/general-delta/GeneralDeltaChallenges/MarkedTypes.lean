import GeneralDeltaChallenges.PositivePacking

/-! # Packing items of nonzero value against bounded supports

An item has an additive label, an integer value and a support of size
at most b. Only disjoint families of length at most the group order
are tested. These are indexed families, so an item with empty support
can occur repeatedly.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

/-- If every short disjoint family of label zero has value zero,
bounded load on individual support vertices bounds the total mass. -/
def MarkedTypes : Prop :=
  ∀ {I V G : Type} [Fintype I] [DecidableEq V] [AddCommGroup G] [Fintype G]
    (g : I → G) (c : I → ℤ) (L : I → Finset V) (b : ℕ) (w : I → ℝ) (D : ℝ),
    (∀ i, c i ≠ 0) → (∀ i, (L i).card ≤ b) → (∀ i, 0 ≤ w i) → 0 ≤ D →
    (∀ v, (∑ i, if v ∈ L i then w i else 0) ≤ D) →
    (∀ m : ℕ, m ≤ Fintype.card G → ∀ f : Fin m → I,
      Pairwise (fun i j ↦ Disjoint (L (f i)) (L (f j))) →
      (∑ i, g (f i)) = 0 → (∑ i, c (f i)) = 0) →
    (∑ i, w i) ≤ 2 * (Fintype.card G : ℝ) * (b : ℝ) * D

end GroupOptimization.GeneralDeltaIP.Packing
