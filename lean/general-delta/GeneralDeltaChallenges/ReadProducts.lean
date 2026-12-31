import GeneralDeltaChallenges.DisplayProduct

/-! # Recovering integral generators from a product encoding -/

namespace GroupOptimization.GeneralDeltaIP.Terminals

open DisplayTree GroupSFM.Machine

def Readable (E : Gain.Encoding) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {X : ∀ i, Rational (n i)} {z : Ω → Value},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ .idx (n i)) → BitData src z → (∀ i, E (n i) (X i) (z i)) →
    ∃ (r : Ω → ℕ) (A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ),
      BitData src (fun i ↦ .integerMatrix (A i)) ∧ ∀ i, Cap.rowSpace (A i) = X i

def ReadProducts : Prop := ∀ E h, Readable E → Readable (products E h)

end GroupOptimization.GeneralDeltaIP.Terminals
