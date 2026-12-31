import GeneralDeltaChallenges.FlowScalarArray

/-! # Discrete corner heights and prices on a split rectangular mesh -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open Finset

abbrev Height := ℕ → ℕ → ℤ

def Bit (z : ℤ) := 0 ≤ z ∧ z ≤ 1

def rank (S : Finset ℕ) (k : ℕ) : ℤ := (S ∩ range k).card

def rim (p : ℕ) (S : Finset ℕ) (k : ℕ) : ℤ := (min p k : ℕ) - rank S k

def Admissible (p m : ℕ) (S : Finset ℕ) (H : Height) : Prop :=
  (∀ r a, p ≤ r ∨ m ≤ a → H r a = 0) ∧
  (∀ r a, Bit (H r a - H (r+1) a) ∧ Bit (H r a - H r (a+1)) ∧
    Bit (H r a - H (r+1) (a+1))) ∧
  (∀ r ≤ p, H r 0 = rim p S (p-r)) ∧ (∀ a ≤ m, H 0 a = rim p S (p+a))

def diff (V : Finset ℕ → ℤ) (p r a : ℕ) :=
  V (rect p (r+1) (a+1)) - V (rect p (r+1) a) - (V (rect p r (a+1)) - V (rect p r a))

def price (V : Finset ℕ → ℤ) (p m : ℕ) (H : Height) : ℤ :=
  ∑ r ∈ range p, ∑ a ∈ range m, diff V p r a * (H r a - H (r+1) (a+1))

def MeshPricing : Prop :=
  ∀ {p m : ℕ} {V : Finset ℕ → ℤ}, Plucker p m V →
    ∀ S, Slots p m S →
      (∃ H, Admissible p m S H ∧ price V p m H = V S - V (range p)) ∧
      ∀ H, Admissible p m S H → V S - V (range p) ≤ price V p m H

end GroupOptimization.GeneralDeltaIP.FlowScalar
