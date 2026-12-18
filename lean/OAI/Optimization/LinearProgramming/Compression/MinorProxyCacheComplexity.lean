import OAI.Optimization.LinearProgramming.Compression.MinorProxyCacheStart
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Uniform polynomial envelopes for the prepared cache entry and its ordinary finite tape. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace MinorProxyCache
open RAM

/-- The full entry, including its final halt, takes at most this fixed quadratic. -/
theorem fromPositiveCost_le_quadratic (n fuel prec src addressEnd : ℕ) :
    fromPositiveCost n fuel prec src addressEnd+1 ≤ polyBound 1000 2 (n+fuel+prec+src+addressEnd) := by
  let S := n+fuel+prec+src+addressEnd
  have hn : n≤S := by dsimp [S]; omega
  have hf : fuel≤S := by dsimp [S]; omega
  have hp : prec≤S := by dsimp [S]; omega
  have hh : headerCost n fuel prec src addressEnd ≤ 634+28*S := by dsimp [headerCost,S]; omega
  rw [fromPositiveCost,allocationCost_eq,cacheCost,visitCost,cap]
  have mul := Nat.mul_le_mul hn (show 4*(fuel+prec+20)+16*fuel+27*prec+228+2≤51*S+310 by omega)
  have cap' : 634+28*S+7*S+4*S+13+(S*(51*S+310)+9)+1≤1000*(S+1)^2 := by ring_nf; omega
  change _ ≤ 1000*(S+1)^2
  omega

/-- The same numeric clock packaged for substitution into an enclosing RAM program. -/
noncomputable def cacheClockPolynomial : Polynomial ℕ := 1000*(Polynomial.X+1)^2

theorem cacheClockPolynomial_eval (s : ℕ) : cacheClockPolynomial.eval s=polyBound 1000 2 s := by
  simp [cacheClockPolynomial,polyBound]

theorem fromPositiveCost_le_polynomial (n fuel prec src addressEnd : ℕ) :
    fromPositiveCost n fuel prec src addressEnd+1 ≤ cacheClockPolynomial.eval (n+fuel+prec+src+addressEnd) := by
  rw [cacheClockPolynomial_eval]
  exact fromPositiveCost_le_quadratic n fuel prec src addressEnd

end MinorProxyCache
end Compression
end LinearProgramming
end Optimization
end OAI
