import GeneralDeltaChallenges.DisplayTransfer
import GeneralDeltaChallenges.Mixed

/-! # Pricing products of disjoint factors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

/-- A padded presentation has zero columns outside its own coordinates.
The group labels can be passed unchanged to either factor. -/
structure Block (N : ℕ) where
  h : ℕ
  T : Matrix (Fin h) (Fin N) ℤ
  extra : Value

variable {N : ℕ}

def Block.input (P : Block N) : Value := .pair (.integerMatrix P.T) P.extra

structure Block.Ready (P : Block N) (E : Encoding) (D : ℕ) : Prop where
  full : LinearIndependent ℚ (overQ P.T).row
  cap : rho (rowSpace P.T) ≤ D
  display : E N (rowSpace P.T) P.extra

structure Duo (N : ℕ) where
  side : Fin N → Bool
  part : Bool → Block N

namespace Duo

variable (A : Duo N)

def input : Value :=
  .pair (.vec N fun i ↦ .bit (A.side i))
    (.pair (A.part false).input (A.part true).input)

def space := rowSpace (A.part false).T ⊔ rowSpace (A.part true).T

def Supported : Prop :=
  ∀ d i j, A.side j ≠ d → (A.part d).T i j = 0

structure Ready (E F : Encoding) (D : ℕ) : Prop where
  support : A.Supported
  left : (A.part false).Ready E D
  right : (A.part true).Ready F D

def keep (d : Bool) (x : Fin N → ℤ) (i : Fin N) := if A.side i = d then x i else 0

def box (d : Bool) (I : Box N) : Box N where
  lower := A.keep d I.lower
  upper := A.keep d I.upper
  bounds := by
    intro i
    unfold keep
    split
    · exact I.bounds i
    decide

end Duo

def productDisplay (E F : Encoding) (D : ℕ) : Encoding := fun N X z ↦
  ∃ A : Duo N, z = A.input ∧ X = A.space ∧ A.Ready E F D

def PairPricing : Prop :=
  ∀ (E F : Encoding) (D g : ℕ), BasePricingAt E D g → BasePricingAt F D g →
    BasePricingAt (productDisplay E F D) D g

def PairRepresentation : Prop :=
  ∀ (E F : Encoding) (P Q : Family) (D : ℕ), Represents E P → Represents F Q →
    RestrictClosed P → RestrictClosed Q →
      Represents (productDisplay E F D) (Flow.Parallel P Q)

def MixedTransfer : Prop :=
  ∀ (E F : Encoding) (s q D : ℕ), 0 < D →
    Represents E (Flow.WingFamily s) → Represents F (Flow.PureAny q) →
    BasePricing E D → BasePricing F D →
      ∀ g k, DisplayPricingAt (productDisplay E F D) D g k

end GroupOptimization.GeneralDeltaIP.Gain
