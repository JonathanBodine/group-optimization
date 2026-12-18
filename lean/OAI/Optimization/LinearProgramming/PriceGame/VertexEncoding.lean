import OAI.Optimization.LinearProgramming.PriceGame.StatesMass
import Mathlib.Logic.Equiv.Fin.Basic

/-! Executable array addresses for the duplicated coordinates of a recursive trial. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace States
namespace Mass

/-- Encode nested coordinate pairs using mixed-radix indexing. Both maps are executable;
the code constructs the equivalence recursively and needs no choice of enumeration. -/
def vertexEquivFin (n : ℕ) : (k : ℕ) → Vertex n k ≃ Fin (n * 2^k)
  | 0 => finCongr (by simp)
  | k + 1 =>
    ((vertexEquivFin n k).prodCongr finTwoEquiv.symm).trans
      (finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_assoc])))

end Mass
end States
end PriceGame
end LinearProgramming
end Optimization
end OAI
