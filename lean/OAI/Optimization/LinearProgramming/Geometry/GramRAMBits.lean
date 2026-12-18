import OAI.Optimization.LinearProgramming.Geometry.GramAlgorithm
import OAI.Optimization.LinearProgramming.Compression.DetRamBits

/-! Register encoding bounds throughout the complete rational Gram projector RAM block. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Geometry

open Matrix RAM Compression
open scoped BigOperators Matrix

/-- The complete workspace satisfies a single polynomial of the dimensions and
the input bit length. -/
theorem gramWorkspaceBits_poly (r n B : ℕ) :
    gramWorkspaceBits r n B ≤ polyBound 640 7 (r+n+B) := by
  let z := r+n+B+1
  have hr : r ≤ z := by dsimp [z]; omega
  have hn : n ≤ z := by dsimp [z]; omega
  have hb : B ≤ z := by dsimp [z]; omega
  have hz : 1 ≤ z := by dsimp [z]; omega
  have hp (k : ℕ) (hk : k ≤ 7) : z^k ≤ z^7 := Nat.pow_le_pow_right hz hk
  change _ ≤ 640*z^7
  calc
    _ ≤ gramWorkspaceBits z z z := by
      dsimp only [gramWorkspaceBits, gramDetBits, dotBitBound]
      gcongr
    _ ≤ _ := by
      dsimp only [gramWorkspaceBits, gramDetBits, dotBitBound]
      nlinarith only [hp 0 (by decide), hp 1 (by decide), hp 2 (by decide),
        hp 3 (by decide), hp 4 (by decide), hp 5 (by decide), hp 6 (by decide)]

end Geometry
end LinearProgramming
end Optimization
end OAI
