import GeneralDeltaIP.ExchangeFinite.Basic
import GeneralDeltaIP.ExchangeLine.Results
import GeneralDeltaIP.ExchangeMoves.Results
import GeneralDeltaIP.ExchangeSlide.Results
import GeneralDeltaIP.ConsoleSwap.Results

/-! # The contact bound on an induced line -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem triple : Triple := tripleOf reread slide

theorem pair : Pair := pairOf reread slide

theorem finiteContact : FiniteContact := finiteOf Console.noSwap triple pair

end GroupOptimization.GeneralDeltaIP.Exchange

namespace GroupOptimization.GeneralDeltaIP.Alignment

theorem contactBound : ContactBound := Exchange.contactBoundOf Exchange.finiteContact

end GroupOptimization.GeneralDeltaIP.Alignment
