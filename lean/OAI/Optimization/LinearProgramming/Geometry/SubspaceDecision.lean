import OAI.Optimization.LinearProgramming.Geometry.LabelTheorem
import OAI.Optimization.LinearProgramming.Geometry.WinningAssignment
import OAI.Optimization.LinearProgramming.Compression.Online
import OAI.Optimization.LinearProgramming.Compression.BitBudget
import OAI.Optimization.LinearProgramming.Compression.MinorOrder

/-! The deterministic marked-coordinate decision procedure of Section 2.3, reducing a
rational complementary basis pair to the paper's compression and extremal-sign algorithms. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Geometry

open Matrix Submodule Compression PriceGame
open scoped Matrix

variable {n r s : ℕ}

/-- The common assignment specification supplied by the minor compression theorem. -/
def AdmissibleMinorAssignment (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (F : ℕ) (f : NonzeroPairMinor D E → ℚ) : Prop :=
  (∀ u, |(f u : ℝ)| ≤ F) ∧ FourLogAccuracy (geoCutoff n : ℝ) (pairMinorLog D E) (fun u => (f u : ℝ))

end Geometry
end LinearProgramming
end Optimization
end OAI
