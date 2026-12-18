import OAI.Optimization.LinearProgramming.FieldTransfer.ProxyPackingRun
import OAI.Optimization.LinearProgramming.Compression.ProxyPrepared
import OAI.Optimization.LinearProgramming.Compression.MinorProxyCacheLayout

/-! Interpret the signed operand stream in the stable minor cache and the rational proxy comparator. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace FieldTransfer
namespace ProxyPacking

open RAM

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- In the rational implementation these are exactly the operands consumed by the
formal proxy-product comparison routine. -/
theorem rational_operandPrefix (pick : Nat → Bool) (mag : Nat → ℚ) (a : Nat → ℤ)
    (offset : ℤ) (D n : Nat) :
    operandPrefix pick mag a offset D n =
      Compression.proxyPowerOperands ((List.range n).filter pick) offset D a mag := rfl

end ProxyPacking
end FieldTransfer
end LinearProgramming
end Optimization
end OAI
