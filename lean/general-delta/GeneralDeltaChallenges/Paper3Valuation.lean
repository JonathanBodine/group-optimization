import GeneralDeltaChallenges.Structural
import Mathlib.Data.Nat.PadicValNat

/-!
# Determinant valuations in Definition 2.2 and Proposition 2.3

The normalized spectrum has an odd element. Its maximum valuation is thus
the span, including in dimension zero, where the spectrum is the singleton {1}.
The basis assertion uses the unnormalized magnitudes from the paper.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Saturation Cap Module

variable {ι : Type} [Fintype ι]

/-- The 2-adic determinant span. -/
def nu (L : Submodule ℚ (ι → ℚ)) : ℕ :=
  sSup (padicValNat 2 '' spectrum L)

/-- Binary rank loss on a set of coordinates. -/
def rankLoss (L : Submodule ℚ (ι → ℚ)) (S : Set ι) : ℕ :=
  finrank ℚ (project L S) - finrank (ZMod 2) (project (modTwo L) S)

/-- Valuations of all nonzero full minors of an integral presentation. -/
def values {r : ℕ} (H : Matrix (Fin r) ι ℤ) : Set ℕ :=
  {v | ∃ I, magnitude H I ≠ 0 ∧ padicValNat 2 (magnitude H I) = v}

/-- Proposition 2.3(2), all assertions concerning the determinant span. -/
def ValuationLaws : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    (∀ {r : ℕ} (H : Matrix (Fin r) E ℤ), Presents H L →
      nu L = sSup (values H) - sInf (values H)) ∧
    nu L ≤ Nat.log 2 (rho L) ∧ nu (dual L) = nu L ∧
    (nu L = 0 → Regular (modTwo L))

/-- Proposition 2.3(3), including both inclusions underlying the codimensions. -/
def ValuationDrop : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (S : Set E)
    [Fintype S] [Fintype ↥(Sᶜ : Set E)],
    project (modTwo L) S ≤ modTwo (project L S) ∧
    modTwo (sectionSpace L Sᶜ) ≤ sectionSpace (modTwo L) Sᶜ ∧
    finrank (ZMod 2) (project (modTwo L) S) + rankLoss L S =
      finrank (ZMod 2) (modTwo (project L S)) ∧
    finrank (ZMod 2) (modTwo (sectionSpace L Sᶜ)) + rankLoss L S =
      finrank (ZMod 2) (sectionSpace (modTwo L) Sᶜ) ∧
    nu (project L S) + nu (sectionSpace L Sᶜ) + rankLoss L S ≤ nu L

end GroupOptimization.GeneralDeltaIP.Paper.S3
