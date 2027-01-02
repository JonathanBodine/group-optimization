import TrimodularIP.Timing.Reduction
import TrimodularIP.SingleCall.Reduction

/-!
# Proposition 2.3. Reduction to binary-time optimization on a short unit box
-/

namespace GroupOptimization.TrimodularIP

/-- Once the unit-box algorithm is available, all preprocessing,
compression, lifting, time and register-width obligations are discharged. -/
theorem trimodular_of_unitBox (solve : UnitBox.BinarySolver) : Trimodular :=
  SingleCall.compose solve

end GroupOptimization.TrimodularIP
