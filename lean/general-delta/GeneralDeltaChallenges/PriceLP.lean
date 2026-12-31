import GeneralDeltaChallenges.Cutting
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Relaxation

/-! # Restricted rational price feasibility

This internal call for f3643ab20b20508c uses the feasibility step of
589fbe2d56f05a48. The caller supplies the index and register units from
the original pricing input, e.g. a positive dimension and a nonempty
vector of fractions with unit denominators. This keeps the literal-free
machine unchanged even when the restricted list is empty.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Polyhedra GroupSFM.Machine GroupConstrainedIP

variable {q r : ℕ}

/-- A positive integral denominator in a rational register, then the numerators. -/
def Price.encode (p : Price r) : Value :=
  .pair (.rat (p.den : ℚ)) (.integerVector p.num)

def priceInput (B : ℕ) (A : Mat ℤ q r) (b : Vec ℤ q) : Value :=
  .pair (.pair (.idx 1) (.rat 1))
    (.pair (.pair (.idx B) (.idx r)) (.pair (.integerMatrix A) (.integerVector b)))

def priceReply (A : Mat ℤ q r) (b : Vec ℤ q) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ p : Vec ℚ r, overQ A *ᵥ p ≤ intVec ℚ b) ∨
    ∃ p : Price r, out = withResult p.encode ∧ overQ A *ᵥ p.val ≤ intVec ℚ b

/-- Only matrix entry widths count towards the operation parameter.
The register bound also takes account of the integer right side. -/
def PriceLP : Prop :=
  ∃ (code : ICode) (d e : ℕ), ∀ (q r B : ℕ) (A : Mat ℤ q r) (b : Vec ℤ q),
    (∀ i j, (A i j).natAbs.size ≤ B) →
    Runs code d e (q + r + B) (priceInput B A b) (priceReply A b)

end GroupOptimization.GeneralDeltaIP.Gain
