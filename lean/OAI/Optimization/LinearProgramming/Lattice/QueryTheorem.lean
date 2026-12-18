import OAI.Optimization.LinearProgramming.Lattice.OracleQuerySize

/-! A uniform, implementation-independent statement of the sign-query result. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice

open SignType

theorem rounding_parameter_bounds (p M : ℕ) :
    let B := 100 * (p + M.size + 12) ^ 6
    p * (2*p + 1 + p * searchPrecision p M) ≤ B ∧
      queryCoefficientWidth p M ≤ B ∧ radixWidth p M * p ≤ B := by
  dsimp [searchPrecision, queryCoefficientWidth, radixWidth, precisionExponent]
  refine ⟨?_, ?_, ?_⟩ <;> zify <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

end Lattice
end LinearProgramming
end Optimization
end OAI
