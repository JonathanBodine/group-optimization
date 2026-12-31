import GeneralDeltaChallenges.BoxCover
import GeneralDeltaChallenges.BoxRounding
import GeneralDeltaChallenges.ClauseCode
import GeneralDeltaChallenges.OptionalLP

/-! # Group pricing for bounded signed pair systems -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Box

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ}

def data (C : System (Fin n)) : Value :=
  let R := (Numbering.fin n).node
  .pair (.idx C.k) (.pair (R.weights C.upper) (R.loads C.bound))

def input (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (data C) (.pair (.integerVector w) L.input))

structure Result (n : ℕ) where
  ok : Prop
  x : Fin n → ℤ

def Result.encode (a : Result n) := Value.pair (.bit (decide a.ok)) (.integerVector a.x)

def feasible (C : System (Fin n)) (L : Labelling.{0} n) (x : Fin n → ℤ) :=
  holds C x ∧ tag L.γ x = L.r

def valid (C : System (Fin n)) (L : Labelling.{0} n) (a : Result n) :=
  a.ok → feasible C L a.x

def succeeds (w : Fin n → ℤ) (a : Result n) (x : Fin n → ℤ) := a.ok ∧ w ⬝ᵥ x ≤ w ⬝ᵥ a.x

def correct (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n) (a : Result n) :=
  valid C L a ∧ ∀ x, feasible C L x → succeeds w a x

def Pricing : Prop :=
  ∀ g r : ℕ, ∃ (q : ICode) (d e : ℕ),
    ∀ {n : ℕ} (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n),
      L.m ≤ g → Clause.Packing (signs C) r →
      let x := input C w L
      Runs q d e (Gain.cost x) x fun out ↦ ∃ a, correct C w L a ∧ out = a.encode

end Box

end GroupOptimization.GeneralDeltaIP.Stable
