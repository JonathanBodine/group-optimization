import GeneralDeltaChallenges.Ports

/-! # Counting opposite transfers in a conformal sum

The total trace is close to a multiple of a prescribed negative root.
We count summands with that exact trace whose entries also vanish on B.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

def Root (t : Transfer) : Prop := Tiny t ∧ t 0 + t 1 + t 2 = 0 ∧ t ≠ 0

def opposite {n m : ℕ} (f : Fin m → Fin n → ℤ) (π : Fin 3 → Fin n)
    (B : Finset (Fin n)) (t : Transfer) : Finset (Fin m) :=
  univ.filter fun i ↦ f i ∘ π = -t ∧ ∀ a ∈ B, f i a = 0

/-- The error allowance covers the two trace positions used in the
estimate and one contribution from each excluded coordinate. -/
def RootCount : Prop :=
  ∀ {n m : ℕ} (f : Fin m → Fin n → ℤ) (π : Fin 3 → Fin n)
    (B : Finset (Fin n)) (t : Transfer) (C W : ℝ),
    Root t → 0 ≤ C → (∀ i, Tiny (f i ∘ π)) →
    (∀ i, f i (π 0) + f i (π 1) + f i (π 2) = 0) →
    (∀ a, ∑ i, |f i a| = |∑ i, f i a|) →
    (∀ j, |((∑ i, f i (π j) : ℤ) : ℝ) + W * (t j : ℝ)| ≤ C) →
    (∀ a ∈ B, ((∑ i, |f i a| : ℤ) : ℝ) ≤ C) →
    W ≤ ((B.card : ℝ) + 2) * C + ((opposite f π B t).card : ℝ)

end GroupOptimization.GeneralDeltaIP.Packing
