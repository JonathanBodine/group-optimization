import OAI.Optimization.LinearProgramming.Lattice.BitSelectorBridge
import OAI.Optimization.LinearProgramming.Lattice.LLLBitNative
import OAI.Optimization.LinearProgramming.OracleSpec.BitStack

/-! A single polynomial-time bit program for the native LLL simultaneous-approximation call. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice
namespace Bit
namespace Selector
open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure

noncomputable def select : Input → ℕ × List ℤ := selectWith lllRows

noncomputable def selectP : Procedure inputCode outputCode select := selectWithP lllRowsP

theorem selectPack {p : ℕ} (M : ℕ) (u : Fin p → ℚ) :
    select (M,List.ofFn u) = ((lllShortSelector M u).1, List.ofFn (lllShortSelector M u).2) :=
  selectWithPack lllRows (fun b hi => lllRows_packMatrix_succ b hi) M u

end Selector
end Bit
end Lattice
end LinearProgramming
end Optimization
end OAI
