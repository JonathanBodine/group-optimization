import OAI.Optimization.LinearProgramming.Compression.ProxyOracle
import OAI.Optimization.LinearProgramming.Lattice.Bisection

/-! The affine and homogeneous forms of the computed proxy vector used by both
realized numerical machines and the canonical lattice-word service. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace DyadicRAM
open OAI.Optimization.LinearProgramming.Lattice
open scoped BigOperators

noncomputable def cachedForm {n : ℕ} (fuel prec : ℕ) (mag : ℕ → ℚ) (row : Fin (n+1) → ℤ) : ℝ :=
  (row (Fin.last n):ℝ) + ∑ i : Fin n, (row i.castSucc:ℝ) *
    logProxyValue prec (mag i) (logProxyNumerator fuel prec (mag i))

def coefficientBudget {n : ℕ} (A : ℤ) (row : Fin (n+1) → ℤ) : Prop :=
  |row (Fin.last n)| + ∑ i : Fin n, |row i.castSucc| ≤ A

end DyadicRAM
end Compression
end LinearProgramming
end Optimization
end OAI
