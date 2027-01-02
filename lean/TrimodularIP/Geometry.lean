import TrimodularIP.Positive.TripleRead
import TrimodularIP.Obstruction.Finite
import TrimodularIP.Sites.Divergence
import TrimodularIP.Reduction.Mathematical

/-!
# Remaining geometric inputs to the optimizer

The site facts of Section 10 are supplied by Sections 5 and 6. Lemma 6.11
discharges the local finite obstruction. The final statement exposes the
uniform global bound separately from all algorithmic obligations.
-/

namespace GroupOptimization.TrimodularIP

theorem heightOne_of_integral (hI : IntegralDecompositions) : Positive.HeightOne :=
  Positive.heightOne hI Representatives.coloringSwitchMarks Positive.siteFacts

theorem positive_of_integral_and_obstruction (hI : IntegralDecompositions)
    (hf : Positive.FiniteObstruction) : PositiveGains :=
  positiveGains_of_finite hI Positive.siteFacts hf

theorem mass_of_global_and_obstruction (hb : Sites.Projection.UniformGlobal)
    (hf : Positive.FiniteObstruction) : WeightOfChargedCircuits :=
  mass_of_integral_finite (Sites.Projection.integral_of_global hb) Positive.siteFacts hf

theorem solve_of_global_and_obstruction (hb : Sites.Projection.UniformGlobal)
    (hf : Positive.FiniteObstruction) (I : TrimodularIP.Instance) (h : IP.RankMinors I.A 3) :
    ∃ a, Short.Trace I a ∧ I.Correct a :=
  Short.solve (mass_of_global_and_obstruction hb hf) I h

theorem positive_of_integral (hI : IntegralDecompositions) : PositiveGains :=
  positive_of_integral_and_obstruction hI Obstruction.finite

theorem mass_of_global (hb : Sites.Projection.UniformGlobal) : WeightOfChargedCircuits :=
  mass_of_global_and_obstruction hb Obstruction.finite

theorem solve_of_global (hb : Sites.Projection.UniformGlobal) (I : TrimodularIP.Instance)
    (h : IP.RankMinors I.A 3) : ∃ a, Short.Trace I a ∧ I.Correct a :=
  Short.solve (mass_of_global hb) I h

end GroupOptimization.TrimodularIP
