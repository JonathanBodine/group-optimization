import TrimodularIP.Positive.SamplingBound

/-!
# The structural bound and mathematical optimization trace
-/

namespace GroupOptimization.TrimodularIP

/-- The height-one lemma, with the marked-site argument and the integral
decomposition theorem supplied. -/
theorem positiveHeightOne : Positive.HeightOne := heightOne_of_integral Caps.integral

theorem negativeGainBound : NegativeGains := negativeGains_of_integral Caps.integral

theorem oneSignReduction : ReductionToNonnegativeGains := oneSign_of_integral Caps.integral

/-- Alternate proof of Theorem 10.1 by finite selection. -/
theorem Positive.by_finite_selection : PositiveGains := positive_of_integral Caps.integral

/-- Theorem 10.1. Use the independent-sampling proof in Theorems 1.3 and 1.1. -/
theorem positiveGainBound : PositiveGains := Positive.by_sampling

/-- Theorem 1.3. No bound on the trial parameter is an input. -/
theorem chargedWeight : WeightOfChargedCircuits :=
  weightOfChargedCircuits_of_onesign oneSignReduction positiveGainBound

/-- The mathematical search at arbitrary rank, independent of the
implementation and bit-complexity assertions of Theorem 1.1. -/
theorem mathematicalOptimizer (I : TrimodularIP.Instance) (h : IP.RankMinors I.A 3) :
    ∃ a, Short.Trace I a ∧ I.Correct a := Short.solve chargedWeight I h

end GroupOptimization.TrimodularIP
