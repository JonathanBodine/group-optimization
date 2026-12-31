import GeneralDeltaChallenges.FiberCode

/-! # Exact pricing with unrestricted integer costs

The factor routine and the exact routine use the same request.
The latter enforces the gain equations over the integers.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM.Machine GroupConstrainedIP

def UnrestrictedCode {Ω : Type} (J : Ω → Task) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ i (I : Box (J i).n) (c : Fin (J i).n → ℤ),
    let x := (J i).query I c
    Runs q d e (cost x) x ((J i).optimal I c)

def CostReduction : Prop :=
  ∀ {Ω : Type} (J : Ω → Task), ExactCode J → UnrestrictedCode J

def ExactPricing : Prop :=
  ∀ {Ω : Type} (J : Ω → Task) (R M : ℕ),
    (∀ i, (J i).Good R M) → FactorCode J → UnrestrictedCode J

end GroupOptimization.GeneralDeltaIP.Gain
