import OAI.Optimization.LinearProgramming.Compression.MinorProxyCacheFromPositive
import OAI.Optimization.LinearProgramming.Compression.MinorProxyCacheBits

/-! A normal-entry polynomial-step, polynomial-bit batch of actual logarithm computations. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace MinorProxyCache
open RAM RAM.Callable

theorem scale_bits (j : ℕ) : ratBits ((2:ℚ)^(j+2))≤j+5 := by
  have h := natCast_ratBits_le (n:=2^(j+2)) (e:=j+2) le_rfl
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

theorem fromPositive_rational_framed (H B n fuel prec src addressEnd : ℕ) (mag : ℕ→ℚ)
    (m : Memory ℚ) (initial : ∀j,ratBits (m.data j)≤H) (h0 : m.index 0=n) (h1 : m.index 1=fuel)
    (h2 : m.index 2=prec) (h3 : m.index 3=src) (h4 : m.index 4=addressEnd)
    (input : ∀i<n,m.data (src+i)=mag i) (positive : ∀i<n,0<mag i) (words : ∀i<n,ratBits (mag i)≤B) :
    let L := buffers n fuel prec src addressEnd
    ∃ t, fromPositive.Run (fun x : ℚ => ratBits x≤cacheBits H B fuel prec) m
      (fromPositiveCost n fuel prec src addressEnd) t ∧ StableCache t L n fuel prec mag ∧ t.index 60=m.index 60 ∧ Retained m t L n (cap fuel prec) := by
  have hH : H≤cacheBits H B fuel prec := by unfold cacheBits; omega
  have h0' : ratBits 0≤cacheBits H B fuel prec := by change 3≤_; unfold cacheBits; omega
  exact fromPositive_framed (fun x : ℚ => ratBits x≤cacheBits H B fuel prec) (fun x => ratBits x≤B)
    n fuel prec src addressEnd mag m (fun j => (initial j).trans hH) h0' h0 h1 h2 h3 h4 input positive words
    (fun j hj => (scale_bits j).trans (by unfold cacheBits; omega)) (rational_nativeSafe H B fuel prec)
    (fun i hi => (numeratorWord_bits fuel prec (positive i hi)).trans (by unfold cacheBits; omega))

end MinorProxyCache
end Compression
end LinearProgramming
end Optimization
end OAI
