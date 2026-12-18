import OAI.Optimization.LinearProgramming.Lattice.BitRoundSemanticCore
import OAI.Optimization.LinearProgramming.Lattice.BitRoundingKernels

/-! The verified repeated-direction controller specialized to the actual Gram projection,
closed integral LLL selector and integer Horner arithmetic. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice
namespace Bit
namespace Driver
open OracleSpec

theorem actual_round_kernel_semantics : RoundKernelSemantics actualKernels where
  selector := actual_selector
  finish := finish_packed
  params := probeParams_packed

end Driver
end Bit
end Lattice
end LinearProgramming
end Optimization
end OAI
