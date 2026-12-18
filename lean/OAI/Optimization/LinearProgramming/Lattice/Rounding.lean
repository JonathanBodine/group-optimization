import OAI.Optimization.LinearProgramming.Lattice.Dirichlet
import OAI.Optimization.LinearProgramming.Lattice.Projection
import OAI.Optimization.LinearProgramming.Lattice.Induction

/-! Bounded integer representatives for all short homogeneous comparisons, including ties. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice

open SignType WithLp

/-- Bound for one direction obtained by simultaneous approximation at precision
`1 / (4 p M)`. It is uniform in the input vector. -/
def directionBound (p M : ℕ) : ℕ := (4 * p * M) ^ p + 1

/-- The radix used to pack at most `p` bounded comparison directions. -/
def comparisonRadix (p M : ℕ) : ℕ := 2 * M * directionBound p M + 2

end Lattice
end LinearProgramming
end Optimization
end OAI
