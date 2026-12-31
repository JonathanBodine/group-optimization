import GeneralDeltaChallenges.Parallel
import GeneralDeltaIP.PotentialStep.Basis

/-! # Pure wirings depend only on the equation space -/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Matrix Gain

variable {N h q A : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

theorem PureWire.fit (wire : PureWire T q A) : Fits (Pure q A) T := ⟨_, T, rfl, wire⟩

theorem pure_of_fit (fit : Fits (Pure q A) T) : PureWire T q A := by
  obtain ⟨_, _, eq, V, finite, D, rep, gr, pack⟩ := fit
  exact ⟨V, finite, D, rep.change eq, gr, pack⟩

end GroupOptimization.GeneralDeltaIP.Flow
