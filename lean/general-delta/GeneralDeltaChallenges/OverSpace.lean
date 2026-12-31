import GeneralDeltaChallenges.DisplayTransfer

/-! # Pricing below an encoded equation space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM.Machine GroupConstrainedIP Cap

/-- The comparison equations span a space containing all input equations. -/
def OverPricingAt (E : Encoding) (D g k : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ (F : Comparison) (z : Value), F.Close E D g k z →
    rowSpace F.H ≤ rowSpace F.T →
    ∀ (I : Box F.n) (c : Fin F.n → ℤ),
    let x := F.encoded z I c
    Runs q d e (cost x) x (F.optimal I c)

/-- A smaller cap can be used for the comparison, at the original group order bound. -/
def OverTransfer : Prop :=
  ∀ (E : Encoding) (C D g k : ℕ), 0 < C → C ≤ D → BasePricingAt E C g →
    OverPricingAt (fun n X z ↦ rho X ≤ C ∧ E n X z) D g k

end GroupOptimization.GeneralDeltaIP.Gain
