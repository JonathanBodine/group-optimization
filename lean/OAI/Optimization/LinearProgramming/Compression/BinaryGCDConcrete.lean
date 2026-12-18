import OAI.Optimization.LinearProgramming.Compression.BinaryGCDRAM
import OAI.Optimization.LinearProgramming.Compression.BinaryDivisionBlock

/-! # Executing the Euclidean algorithm on the fixed arithmetic RAM -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open RAM

/-- Euclid's loop instantiated with its actual scalar quotient/remainder program. -/
def euclidGCDBlock : Block := euclidLoopWith quotientRemainderBlock

/-- The caller can retain its original operands in scalar registers 6 and 7
while this block runs. Scalar 8 is preinitialized to zero. -/
theorem euclidGCDBlock_spec (m : Memory ℚ) (a b k : ℕ) {P : ℚ → Prop} (hm : m.AllData P)
    (ha : m.data 0 = (a : ℚ)) (hbv : m.data 1 = (b : ℚ)) (hk : m.index 0 = k)
    (hz : m.data 8 = 0) (haK : a < 2^k) (hbK : b < 2^k)
    (hP : ∀ v : ℕ, v ≤ 2^(2*k+2) → P (v : ℚ)) :
    ∃ (steps : ℕ) (z : Memory ℚ), Block.Eval (Memory.AllData P) euclidGCDBlock m steps z ∧
      steps ≤ 2*k * (16*k+17) + 1 ∧ z.data 0 = (a.gcd b : ℕ) ∧ z.data 1 = 0 ∧
      (∀ i, 6 ≤ i → z.data i = m.data i) ∧ (∀ i, i ≠ 1 → z.index i = m.index i) := by
  apply euclidLoopWith_spec _ m a b hm ha hbv hk hz haK hbK
  constructor
  intro s v w hmem hv hw hsk hvK hwp hwK
  obtain ⟨n, z, he, ht, hr, hfix, _hq, hdata, hindex⟩ :=
    quotientRemainderBlock_spec s v w k hmem hv hw hsk hvK hwp hwK hP
  exact ⟨n, z, he, ht, hr, hfix, hdata, hindex⟩

end Compression
end LinearProgramming
end Optimization
end OAI
