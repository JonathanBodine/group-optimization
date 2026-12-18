import OAI.Optimization.LinearProgramming.Recovery.ConstraintBases
import OAI.Optimization.LinearProgramming.Recovery.Layout
import OAI.Optimization.LinearProgramming.PrimalDual.InputSize

/-! Entry heights for the physical row-packing/Gram route. Both rounds use inputs
from the original stored pair and freshly installed zero/one flags. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery

open Matrix RAM Polynomial
open _root_.OAI.Optimization.LinearProgramming.Geometry
open scoped Matrix

theorem maskedEquations_bits {r n B : ℕ} (E : Matrix (Fin r) (Fin n) ℚ) (S : Finset (Fin n))
    (h : ∀ i j,ratBits (E i j) ≤ B) (b : 3 ≤ B) :
    ∀ i j,ratBits (maskedEquations E S i j) ≤ B := by
  have h0 : ratBits 0 ≤ B := (by decide : ratBits 0 ≤ 3).trans b
  have hid (i j : Fin n) : ratBits ((1 : Matrix (Fin n) (Fin n) ℚ) i j) ≤ B := by
    rw [Matrix.one_apply]; split
    · exact (by decide : ratBits 1 ≤ 3).trans b
    · exact h0
  have hP : (Presentation.fromKernel E).entriesSatisfy (fun x=>ratBits x ≤ B) := ⟨h,hid⟩
  exact (Presentation.restrict_entries hP h0 S).1

end Recovery
end LinearProgramming
end Optimization
end OAI
