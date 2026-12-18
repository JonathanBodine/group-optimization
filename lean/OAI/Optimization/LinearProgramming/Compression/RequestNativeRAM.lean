import OAI.Optimization.LinearProgramming.Compression.ProjectionAffineHeight
import OAI.Optimization.LinearProgramming.RAM.Array
import OAI.Optimization.LinearProgramming.Compression.RequestNative
import OAI.Optimization.LinearProgramming.Lattice.DyadicEntrySize
import OAI.Optimization.LinearProgramming.Lattice.QuerySize
import OAI.Optimization.LinearProgramming.Compression.RequestQueries

/-! A single concrete RAM trace for the basis inspection in a native minor request,
with a dimension-only polynomial bit bound for every intermediate scalar. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace RequestScreen

open RAM

/-- Polynomial budget for one numerator/denominator produced by sign rounding. -/
def requestRoundBitsFormula {R : Type*} [CommSemiring R] (d : R) : R :=
  let m := 3*d+10
  let p := d+1
  (m + (4*(p+1)+m+6)*(p+1) + 3)*p

private theorem requestRoundingBudget_size (d : ℕ) :
    ((d+2)*(requestCutoff d+3)).size ≤ 3*d+10 := by
  have hd : d+3 ≤ 2^(d+3) := Nat.lt_two_pow_self.le
  have hK : requestCutoff d ≤ 2^(2*d+5) := by
    change 2^(d+2)*(d+3) ≤ _
    convert Nat.mul_le_mul_left (2^(d+2)) hd using 1
    rw [← pow_add]
    congr 1
    omega
  have hthree : 3 ≤ 2^(2*d+5) := by
    calc 3 ≤ 2^2 := by decide
         _ ≤ 2^(2*d+5) := Nat.pow_le_pow_right (by decide) (by omega)
  have hk' : requestCutoff d + 3 ≤ 2^(2*d+7) := by
    rw [show 2*d+7 = (2*d+5) + 2 by omega, pow_add]; omega
  have hm : (d+2)*(requestCutoff d+3) ≤ 2^(3*d+9) := by
    calc
      _ ≤ 2^(d+2)*2^(2*d+7) := Nat.mul_le_mul (Nat.lt_two_pow_self.le) hk'
      _ = _ := by rw [← pow_add]; congr 1; omega
  simpa [Nat.size_pow] using Nat.size_le_size hm

/-- The homogeneous sign-rounding width at the request budget is bounded in
terms of the number of coefficients alone. -/
theorem requestRoundBits_width (d : ℕ) :
    affineCommitWidth d ((d+2)*(requestCutoff d+3)) ≤ requestRoundBitsFormula d := by
  have hs := requestRoundingBudget_size d
  unfold affineCommitWidth Lattice.radixWidth Lattice.precisionExponent requestRoundBitsFormula
  dsimp only
  gcongr

end RequestScreen
end Compression
end LinearProgramming
end Optimization
end OAI
