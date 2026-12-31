import GeneralDeltaChallenges.PolynomialStable
import GeneralDeltaChallenges.ClauseCode

/-! # Signed binary constraints with a polynomial test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause.Tested

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine

variable {n : ℕ} (C : System (Fin n))

def input (w : Fin n → ℤ) : Value :=
  let R := (Numbering.fin n).node
  .pair (.pair (.idx 1) (.rat 1))
    (.pair (.pair (R.bits (allowed C)) (R.graph C.relation)) (.integerVector w))

def bits (b : Fin n → Bool) := univ.filter fun i => b i = true

def answer (w : Fin n → ℤ) (L : Finset (Fin n) → Prop) (a : Reply (Fin n)) :=
  let b := fun i ↦ decide (i ∈ a.chosen)
  (a.ok → Fits C b ∧ L (bits b)) ∧
    ∀ d, Fits C d → L (bits d) → a.ok ∧ value w d ≤ value w b

def Pricing : Prop :=
  ∀ {g d r : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {C : ∀ i, System (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
    {L : ∀ i, Finset (Fin (n i)) → Prop},
    BitData src (fun i => input (C i) (w i)) → Polynomial.Tests src L →
    (∀ i, Polynomial.Checkable g d (L i)) → (∀ i, Packing (C i) r) →
    ∃ b : ∀ i, Reply (Fin (n i)), (∀ i, answer (C i) (w i) (L i) (b i)) ∧
      BitData src (fun i => (b i).encode (Numbering.fin (n i)))

end GroupOptimization.GeneralDeltaIP.Stable.Clause.Tested
