import GeneralDeltaChallenges.ExactPricing
import GeneralDeltaChallenges.Pricing

/-! # Encoding a gain congruence and pricing on a regular factor

The original finite group is given by its numbered table. The gain
congruence contributes one residue per gain coordinate. The program
receives the original data, including the modulus, on its input tape.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP

def Task.Extends (J : Task) (L : Labelling.{0} J.n) : Prop :=
  L.m = J.L.m * J.S ^ J.r ∧ ∀ x : Fin J.n → ℤ,
    label L.γ x = L.r ↔
      label (augmentedLabel J.S J.W J.L.γ) x = augmentedTarget J.S J.t J.L.r

def FactorTable : Prop :=
  ∀ R U : ℕ, ∃ (q : ICode) (d e : ℕ), ∀ J : Task, J.r ≤ R → 0 < J.S → J.S ≤ U →
    Runs q d e (cost J.data) J.data fun out ↦
      ∃ L : Labelling.{0} J.n, out = L.input ∧ J.Extends L

/-- Full row rank and normalized cap one are enough for the relaxed
equations. This includes an independent basis of a TU comparison. -/
def RegularFactor : Prop :=
  ∀ {Ω : Type} (J : Ω → Task) (R U g : ℕ),
    (∀ i, (J i).r ≤ R ∧ 0 < (J i).S ∧ (J i).S ≤ U ∧ (J i).L.m ≤ g ∧
      LinearIndependent ℚ (overQ (J i).T).row ∧ Cap.AtMost (Cap.rowSpace (J i).T) 1) →
    FactorCode J

end GroupOptimization.GeneralDeltaIP.Gain
