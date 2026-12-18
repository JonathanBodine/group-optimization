import OAI.Optimization.LinearProgramming.Contract.AppOracleMachine
import OAI.Optimization.LinearProgramming.OracleSpec.Machine
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas

/-! Independent specifications for the extremal amplification and monotone contraction
applications. A query must actually have the advertised shape on every legal transcript. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Contract

open RAM OracleSpec

def bitApproximation {n : ℕ} (z : Fin n → ℤ) : Word :=
  (List.ofFn z).flatMap (fun a => decide (a < 0) :: encodeNat a.natAbs)

end Contract
end LinearProgramming
end Optimization
end OAI
