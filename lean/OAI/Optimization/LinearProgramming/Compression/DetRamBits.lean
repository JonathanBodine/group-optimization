import OAI.Optimization.LinearProgramming.Compression.DetCircuit
import OAI.Optimization.LinearProgramming.Compression.Elimination

/-! The compiled determinant's full rational RAM trace, including the temporary registers. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
open OAI.Optimization.LinearProgramming.RAM

/-- A bound for every intermediate register at every pass of the square determinant circuit. -/
def detRegisterBits (n B : ℕ) : ℕ := 3 + (n+B+2*B*n^2+3)*(n+2)

end Compression
end LinearProgramming
end Optimization
end OAI
