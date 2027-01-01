import GeneralDeltaChallenges.Paper1Pricing

/-! # Radix refinement (8.1) on the translated local box -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Matrix Finset

namespace Radix

variable {n : ℕ}

def low (c u : Fin n → ℤ) : ℤ := ∑ i, min 0 (c i * u i)
def weights (Q : ℕ) (c : Fin n → ℤ) : Fin n → ℤ := fun i ↦ (Q : ℤ)^n * c i + (Q : ℤ)^i.val
def offset (Q : ℕ) (c u : Fin n → ℤ) := 1 - (Q : ℤ)^n * low c u

def digit (Q : ℕ) (z : ℤ) (j : ℕ) : ℤ := ((z - 1) / (Q : ℤ)^j) % Q

end Radix

namespace Slice

variable (I : Slice)

def readPoint (p : I.Quote) : I.Point :=
  fun i ↦ Radix.digit I.J.S (p.num 0 / p.den) i.val

def radix (c : I.Point) : Prop :=
  2 ≤ I.J.S ∧ (∀ j, I.u j < (I.J.S : ℤ)) ∧
    I.c = Radix.weights I.J.S c ∧ I.b = Radix.offset I.J.S c I.u

def refines (c : I.Point) : Prop :=
  (∀ x, x ∈ Set.Icc 0 I.u → 1 ≤ I.profit x) ∧
  (∀ x y, x ∈ Set.Icc 0 I.u → y ∈ Set.Icc 0 I.u →
    c ⬝ᵥ x < c ⬝ᵥ y → I.profit x < I.profit y) ∧
  Set.InjOn I.profit (Set.Icc 0 I.u)

def decodes : Prop :=
  ∀ p : I.Quote, ∀ x, I.X x → p.val 0 = (I.profit x : ℚ) → I.readPoint p = x

end Slice

end GroupOptimization.GeneralDeltaIP.Paper.S1
