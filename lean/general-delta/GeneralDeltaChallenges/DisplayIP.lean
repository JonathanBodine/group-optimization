import GeneralDeltaChallenges.Subdivision
import GeneralDeltaChallenges.SignedBlock
import GeneralDeltaChallenges.Reduction

/-! # Moving original-row displays through the short query -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

/-- Copying adds only the map back to the original coordinate labels. -/
def copied (P : Encoding) : Encoding := fun N Y w ↦
  ∃ (n : ℕ) (π : Fin N → Fin n) (X : Submodule ℚ (Fin n → ℚ)) (z : Value),
    Function.Surjective π ∧ Y = Replication.copies X π ∧ P n X z ∧
      w = .pair z (Reading.Path.labels π)

/-- Size bounds on extra data keep the outer time bound in the original dimensions. -/
def ShortDisplay (P : Encoding) (t : ℕ) : Prop :=
  ∀ n X z, P n X z → cost z ≤ (n+2)^t

def WithDisplay (P : Encoding) (D : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ (I : Instance) (z : Value), I.Promised D →
    P I.m I.kernel z → Solves q d e (I.m + I.n) (.pair I.input z) I.Correct

def DisplayIP : Prop :=
  ∀ (P : Encoding) D a t, 0 < D → ShortDisplay P t →
    (∀ n X z, P n X z → d₂ X ≤ a) → BasePricingAt (copied P) D D → WithDisplay P D

namespace Reading

def ApplyPath : Prop :=
  ∀ D k, ConvertAt (copied (nearMatrix D k)) (nearMatrix D k) D

def Short : Prop := ∃ t, ∀ D k, ShortDisplay (nearMatrix D k) t

def SignedGuide : Prop :=
  ∀ D C k : ℕ, 0 < D → WithDisplay (nearMatrix C k) D

/-- A signed reading matrix provided as the actual inequality matrix
does not require any supplementary input to the program. -/
def SignedIP : Prop :=
  ∀ D : ℕ, 0 < D → ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, I.Promised D →
    (∀ i, Simple (I.A i)) → grounded I.A →
      Solves q d e (I.m + I.n) I.input I.Correct

end Reading

end GroupOptimization.GeneralDeltaIP.Gain
