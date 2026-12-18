import OAI.Optimization.LinearProgramming.PriceGame.MarketBitStackBridge
import OAI.Optimization.LinearProgramming.PriceGame.MarketInputsMachine
import OAI.Optimization.LinearProgramming.PriceGame.LearningGenerationCost

/-! Rational input for the serialized Bellman computation. The bit machine collects every
edge cost and terminal reward, computes a common positive denominator, scales signed entries,
and returns this denominator with the table. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Market
namespace GridMachine
namespace Table
namespace Input
open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure
open Quiver Potentials

/-- Signed numerator times the exact natural quotient of denominators. -/
noncomputable def scaleProgram : Procedure (prodCode Nat.bits ratCode) intCode
    (fun x => Grid.scaleInput x.1 x.2) := by
  let D := first Nat.bits ratCode
  let q := second Nat.bits ratCode
  let factor := natToInt.comp (binaryDiv.comp (D.pair (ratDen.comp q)))
  exact intMul.comp ((ratNum.comp q).pair factor)

variable {V : Type*} [Quiver V] {n : ℕ} (index : V ≃ Fin n)
variable (w : ∀ {a b : V}, (a ⟶ b) → ℚ) (r : V → ℚ)
variable (out : (a : V) → List (Σ b : V, a ⟶ b)) (ident : ∀ {a b : V}, (a ⟶ b) → ℕ)

end Input
end Table
end GridMachine
end Market
end PriceGame
end LinearProgramming
end Optimization
end OAI
