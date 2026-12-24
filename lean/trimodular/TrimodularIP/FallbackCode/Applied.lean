import TrimodularIP.FallbackCode.Fallback
import TrimodularIP.BitCode.Composition
import TrimodularIP.RepresentativeCode.Column

/-! # Unconditional paid and expensive price branches -/

namespace GroupOptimization.TrimodularIP.FallbackCode

theorem timedPriced : Priced :=
  priced Nearby.timedDynamic RepresentativeCode.timedRepresentative

theorem timedFallback : Fallback :=
  fallback timedPriced

end GroupOptimization.TrimodularIP.FallbackCode
