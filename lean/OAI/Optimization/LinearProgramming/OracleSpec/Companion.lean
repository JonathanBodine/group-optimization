import OAI.Optimization.LinearProgramming.OracleSpec.Compression
import OAI.Optimization.LinearProgramming.Compression.Representatives
import OAI.Optimization.LinearProgramming.Compression.AffineValue
import OAI.Optimization.LinearProgramming.Compression.ProjectionSmallPoint
import OAI.Optimization.LinearProgramming.Compression.MinorIndex
import OAI.Optimization.LinearProgramming.Compression.OfflineBudget

/-! The simultaneous, offline assertion of minor-log compression in the public specification. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace OracleSpec
namespace MinorLog

open scoped BigOperators

/-- The public strictly increasing lists carry precisely the same data as the polynomial
proof's canonical row and column order embeddings. -/
def squareEquiv (r n : ℕ) : Square r n ≃ Compression.SquareMinorIndex r n where
  toFun u := ⟨u.order, .ofStrictMono u.rows u.increasingRows, .ofStrictMono u.cols u.increasingCols⟩
  invFun u := ⟨u.1, u.2.1, u.2.2, u.2.1.strictMono, u.2.2.strictMono⟩
  left_inv u := by cases u; rfl
  right_inv u := by rcases u with ⟨k, r, c⟩; rfl

/-- Transport both the matrix tag and the nonzero determinant requirement. -/
def indexEquiv {d e n : ℕ} (D : Matrix (Fin d) (Fin n) ℚ) (E : Matrix (Fin e) (Fin n) ℚ) :
    Index D E ≃ Compression.NonzeroPairMinor D E :=
  (Equiv.sumCongr (squareEquiv d n) (squareEquiv e n)).subtypeEquiv fun u ↦ by
    cases u with
    | inl u => cases u; rfl
    | inr u => cases u; rfl

theorem indexEquiv_minor {d e n : ℕ} (D : Matrix (Fin d) (Fin n) ℚ)
    (E : Matrix (Fin e) (Fin n) ℚ) (u : Index D E) :
    Compression.pairMinorValue D E (indexEquiv D E u).val = minor D E u.val := by
  rcases u with ⟨u, hu⟩
  cases u with
  | inl u => cases u; rfl
  | inr u => cases u; rfl

end MinorLog
end OracleSpec
end LinearProgramming
end Optimization
end OAI
