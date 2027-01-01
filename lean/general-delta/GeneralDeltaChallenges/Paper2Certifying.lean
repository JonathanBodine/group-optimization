import GeneralDeltaChallenges.Paper2Prices

/-! # Theorem 2.7(2). Explicit certificates for both LP formats -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Certifying

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {m n : ℕ}

def input (A : Mat ℤ m n) (b : Fractions m) (c : Fractions n) :=
  Value.pair (.integerMatrix A) (.pair (.fractions b) (.fractions c))

/-- Independent directions on the positive columns of a standard form solution. -/
def corner (A : Mat ℤ m n) (x : Vec ℚ n) : Prop :=
  ∀ d, overQ A *ᵥ d = 0 → (∀ j, x j = 0 → d j = 0) → d = 0

/-- The flags are feasibility and boundedness, respectively.
The equality multiplier is an unrestricted signed rational vector. -/
def Standard (A : Mat ℤ m n) (b : Vec ℚ m) (c : Vec ℚ n) (out : Value) : Prop :=
  (∃ y : Vec ℚ m,
    out = .pair (.pair (.bit false) (.bit false)) (.rats y) ∧
    0 ≤ (overQ A)ᵀ *ᵥ y ∧ b ⬝ᵥ y < 0) ∨
  (∃ x d : Fractions n, out = .pair (.pair (.bit true) (.bit false))
      (.pair (.fractions x) (.fractions d)) ∧
    0 ≤ x.val ∧ overQ A *ᵥ x.val = b ∧ 0 ≤ d.val ∧ overQ A *ᵥ d.val = 0 ∧
    0 < c ⬝ᵥ d.val) ∨
  ∃ (x : Fractions n) (y : Vec ℚ m),
    out = .pair (.pair (.bit true) (.bit true)) (.pair (.fractions x) (.rats y)) ∧
    0 ≤ x.val ∧ overQ A *ᵥ x.val = b ∧ c ≤ (overQ A)ᵀ *ᵥ y ∧
    c ⬝ᵥ x.val = b ⬝ᵥ y ∧ corner A x.val

/-- Even the dimension bound suffices for the two programs. For inequalities,
the rank condition in LPReply is guaranteed whenever there is any vertex. -/
def CertifyingLP : Prop :=
  ∃ (p q : Code) (d e f g : ℕ),
    ∀ {m n : ℕ} (A : Mat ℤ m n) (b : Fractions m) (c : Fractions n),
      ((∃ x, Vertex A b.val x) → (overQ A).rank = n) ∧
      Prices.Arithmetic p d e (m+n) (input A b c) (LPReply A b.val c.val) ∧
      Prices.Arithmetic q f g (m+n) (input A b c) (Standard A b.val c.val)

end GroupOptimization.GeneralDeltaIP.Paper.S2.Certifying

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

def RoundingAndLP : Prop := Prices.ShortPrices ∧ Certifying.CertifyingLP

end GroupOptimization.GeneralDeltaIP.Paper.S2
