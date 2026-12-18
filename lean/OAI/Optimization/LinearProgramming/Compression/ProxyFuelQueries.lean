import OAI.Optimization.LinearProgramming.Compression.ProxyFuel
import OAI.Optimization.LinearProgramming.Compression.CommitQueryCost
import OAI.Optimization.LinearProgramming.Compression.RequestQueries
import OAI.Optimization.LinearProgramming.Compression.AdaptiveRequests

/-! The manuscript cutoff dominates every adaptive sign query in both homogeneous rounding
calls and every bisection comparison. The estimates cover all generator lists at once. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open scoped BigOperators
open OAI.Optimization.LinearProgramming.Lattice

/-- The attainable query width in the commitment to the generator coordinates. -/
theorem manuscript_commit_fuel (N j : ℕ) (hj : j ≤ paperWidth N) :
    let M := (j+1)*fiberProjectionBudget j (paperWidth N) (epochHeightFor N j)+1
    paperRadius N+7+(j+1)+queryCoefficientWidth (j+1) M ≤ manuscriptProxyFuel N := by
  dsimp only
  apply manuscript_rounding_fuel
  · unfold paperWidth at hj; omega
  · exact manuscript_commit_inputWidth N j hj

/-- The attainable width when sign rounding is used on the generator list plus the request. -/
theorem manuscript_request_fuel (N j : ℕ) (hj : j ≤ paperWidth N) :
    let d := j+1
    let M := (d+2)*(requestCutoff d+3)
    paperRadius N+7+(d+1)+queryCoefficientWidth (d+1) M ≤ manuscriptProxyFuel N := by
  dsimp only
  apply manuscript_rounding_fuel
  · unfold paperWidth at hj; omega
  · exact manuscript_request_inputWidth N j hj

/-- For either rounding call, the global cutoff controls the full affine L1 norm,
including the separate constant term, on the actual history of the supplied selector. -/
theorem manuscript_rounding_query_l1 {N d M : ℕ} (x : Fin d → ℝ) (hM : 0 < M)
    (select : (Fin (d+1) → ℚ) → ℕ × (Fin (d+1) → ℤ))
    (hsel : ∀ u, 0 < (select u).1 ∧ (select u).1 ≤ searchDenominator (d+1) M ^ ((d+1)+1) ∧
      ∀ i, |((select u).1 : ℚ) * u i - (select u).2 i| ≤ 1 / (8 * ((d+1 : ℕ) : ℚ) * M))
    (negative : (Fin d → ℤ) → ℤ → Bool)
    (ho : ∀ a c, negative a c = true ↔ requestForm x a + c < 0)
    (row : Fin (d+1) → ℤ) (hr : row ∈
      SignQueries.history (affineCommitReply negative) (roundingProgramWith M select))
    (hfill : paperRadius N+7+(d+1)+queryCoefficientWidth (d+1) M ≤ manuscriptProxyFuel N) :
    (2 : ℤ)^(paperRadius N+7) * (|row (Fin.last d)| + ∑ i : Fin d, |row i.castSucc|) ≤
      2^manuscriptProxyFuel N := by
  obtain ⟨ha, hcap⟩ := computeCommitWith_query_l1 x hM select hsel negative ho row hr hfill
  exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans hcap

end Compression
end LinearProgramming
end Optimization
end OAI
