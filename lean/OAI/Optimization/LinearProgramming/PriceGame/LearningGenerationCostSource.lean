import OAI.Optimization.LinearProgramming.PriceGame.LearningGenerationCostComplete
import OAI.Optimization.LinearProgramming.PriceGame.LearningGenerationCostOrdering
import OAI.Optimization.LinearProgramming.PriceGame.LearningOrderingReference

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Learning
namespace GenerationCost

open ExactQuantumFactoring.BitStackProgram

/-- Every candidate, including rejected ones, occurs at the same index in both
enumerations. The noncomputable reference ordering has therefore been compiled. -/
theorem historicalCodes_eq {n cap : ℕ} (s : Experts.Feature n → Finset ℚ) (h : n*n ≤ cap) :
    historicalCodes cap (historyRows s) = (Experts.codes s).map serializeCell := by
  rw [Experts.codes_eq_pi]
  exact (reference_pi_cartesian s h).symm

/-- Equality of the actual ordered expert lists. The indices can be used
unchanged by the fixed-share weights, score arrays, and trial traces. -/
theorem generateWire_eq_generate {p R : ℕ} (a : Fin (p+1)) (hp : p ≤ 65)
    (s : Experts.Feature (p+1) → Finset ℚ) :
    generateWire (66*66) R a (historyRows s) = Experts.generate R a s := by
  have hcap : (p+1)*(p+1) ≤ 66*66 := Nat.mul_le_mul (by omega) (by omega)
  unfold generateWire Experts.generate
  rw [historicalCodes_eq s hcap, List.filterMap_map]
  apply congrArg (fun k => (Experts.codes s).filterMap k)
  funext code
  exact congrArg (cellRepresentative R a) (observe_serializeCell s code)

end GenerationCost
end Learning
end PriceGame
end LinearProgramming
end Optimization
end OAI
