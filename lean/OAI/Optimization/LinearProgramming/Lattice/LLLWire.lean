import OAI.Optimization.LinearProgramming.Lattice.QueryWire
import OAI.Optimization.LinearProgramming.Lattice.QueryTheorem
import OAI.Optimization.LinearProgramming.Lattice.LLLRounding

/-! The concrete native LLL sign-rounding algorithm, with the repository's serialized wire format. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice

open OracleSpec SignType

/-- Ternary comparison responses in the bit oracle have the usual sign interpretation. -/
def orderOfSign : SignType → Ordering | .neg => .lt | .zero => .eq | .pos => .gt

end Lattice
end LinearProgramming
end Optimization
end OAI
