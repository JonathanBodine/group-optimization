import OAI.Optimization.LinearProgramming.RAM.TapeBits
import OAI.Optimization.LinearProgramming.Farkas.Basic
import OAI.Optimization.LinearProgramming.Compression.ProjectionSmallPoint
import GroupOptimization.LP.Core

/-! Converting witness heights into the scalar RAM's binary input convention. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open scoped BigOperators Matrix
open RAM

/-- Any coefficient on the input tape contributes to its total binary length. -/
theorem ratBits_le_totalBits_of_mem {q : ℚ} {tape : List ℚ} (hq : q ∈ tape) :
    ratBits q ≤ totalBits tape := RAM.member_bits_le_totalBits hq

/-- The scalar tape has at least one bit per entry, including zero entries. -/
theorem tape_length_le_totalBits (tape : List ℚ) : tape.length ≤ totalBits tape :=
  RAM.entry_count_le_totalBits tape

end Compression
end LinearProgramming
end Optimization
end OAI
