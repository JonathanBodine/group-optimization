import OAI.Optimization.LinearProgramming.Compression.ServiceReadHeader
import OAI.Optimization.LinearProgramming.Compression.ServiceAddressPlan
import OAI.Optimization.LinearProgramming.RAM.Array

/-! Primitive transfer of constructed exponents into the cache's address registers. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open RAM

/-- Scalar 4 contains the constructed cutoff exponent and scalar 3 contains the
precision exponent. Counting against each writes the two address values without
looking at any scalar bits. -/
def proxyExponentCounters : Block := .seq (headerToAddress 4 1) (headerToAddress 3 2)

theorem proxyExponentCounters_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (s : Memory K) (fuel prec : ℕ) (hf : s.data 4 = (fuel:K))
    (hk : s.data 3 = (prec:K)) (hs : s.AllData P) (h1 : P 1)
    (hn : ∀ j ≤ max fuel prec, P (j:K)) :
    ∃ t, Block.Eval (Memory.AllData P) proxyExponentCounters s ((4*fuel+4)+(4*prec+4)) t ∧
      t.index 1 = fuel ∧ t.index 2 = prec ∧
      (∀ i, i≠1 → i≠2 → t.index i = s.index i) ∧
      ∀ i, i≠0 → i≠6 → t.data i = s.data i := by
  obtain ⟨a,ea,a1,ai,ad⟩ := headerToAddress_spec P s 4 1 fuel (by decide) (by decide)
    hf hs h1 (fun j hj => hn j (hj.trans (le_max_left _ _)))
  obtain ⟨t,et,t2,ti,td⟩ := headerToAddress_spec P a 3 2 prec (by decide) (by decide)
    ((ad 3 (by decide) (by decide)).trans hk) ea.safe_end h1
    (fun j hj => hn j (hj.trans (le_max_right _ _)))
  exact ⟨t,ea.seq et,(ti 1 (by decide)).trans a1,t2,
    fun i h₁ h₂ => (ti i h₂).trans (ai i h₁),fun i h₀ h₆ => (td i h₀ h₆).trans (ad i h₀ h₆)⟩

end Compression
end LinearProgramming
end Optimization
end OAI
