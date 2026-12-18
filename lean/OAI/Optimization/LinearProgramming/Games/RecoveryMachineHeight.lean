import OAI.Optimization.LinearProgramming.OracleSpec.Arithmetic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Games
namespace RecoveryMachine

open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure

theorem int_length (z : ℤ) : (intCode z).length = z.natAbs.size + 3 := by
  simp [intCode,intData,prodCode,pairBits_length,boolCode,Nat.size_eq_bits_len]
  omega

end RecoveryMachine
end Games
end LinearProgramming
end Optimization
end OAI
