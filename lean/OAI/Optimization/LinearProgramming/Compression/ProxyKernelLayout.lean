import OAI.Optimization.LinearProgramming.FieldTransfer.Execution

/-! Static dispatch and caller-address checks for separately linked RAM routines. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.FieldTransfer

/-- An instruction only writes address registers below `b`. Indirect address
writes are excluded; indirect scalar stores do not change the address bank. -/
def addressWritesBelow (b : ℕ) : Instr → Bool
  | .addrConst d _ | .addrCopy d _ | .incr d _ | .decr d _ | .addrLoad d _ => decide (d < b)
  | .addrStore _ _ => false
  | _ => true

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

end Compression
end LinearProgramming
end Optimization
end OAI
